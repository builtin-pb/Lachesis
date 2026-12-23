import Proofs.Snapshot.Shared.Slice.Fragment
import Proofs.Snapshot.Shared.Project.Stretch

/-!
# Presence and absence at guarded sites

If every incoming edge from below stays at or below an observation,
a trace seen past it has a witness there. If every incoming edge from
below avoids it, it never ran. The same operand calculation proves the
control fact and the addresses. Unknown decisions are universal.
-/
namespace Lachesis.Slice.Fragment
open Flow Project

def guided (b : Fragment) (ρ : Valuation) (good : Nat → Bool) (p : Nat) : Line → Bool
  | (none,.bra dest) => good dest
  | (some (d,positive),.bra dest) =>
    (b.live p).contains d &&
      good (if (((b.view p).form d).eval ρ != 0) == positive then dest else p+1)
  | _ => false

/-- An exit taken on a different path cannot explain an earlier
observation in this pass. -/
def allowOutside (b : Fragment) (good : Nat → Bool) (q : Nat) :=
  decide (q < b.first ∨ b.last < q) || good q

/-- Inductive assertion on positions, up to the first crossing of t.
An unreachable branch arm need not preserve the assertion. -/
def paths (b : Fragment) (code : List Line) (ρ : Valuation) (t : Nat) (good : Nat → Bool) :=
  good b.first && sectionOK code b.first t fun p l =>
    !good p || edges (b.allowOutside good) code.length p l.1 l.2 ||
      b.guided ρ (b.allowOutside good) p l

def required (b : Fragment) (code : List Line) (ρ : Valuation) (t : Nat)
    (keep : Nat → Bool := fun _ => true) :=
  b.paths code ρ t (fun q => decide (q ≤ t) && keep q)

def excluded (b : Fragment) (code : List Line) (ρ : Valuation) (t : Nat) :=
  b.paths code ρ t (fun q => q != t)

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {i j k t p u v : Nat} {b : Fragment} {ρ : Valuation}
    (h : b.Image x i j ρ) (start : x.st 0 = e.start)

namespace Image
include h start

theorem next {good : Nat → Bool}
    (path : b.paths e.code ρ t good) (lo : i ≤ k) (hi : k < j)
    (live : k < rs.length) (below : (x.st k).pc < t) (pre : good (x.st k).pc) :
    good (x.st (k+1)).pc := by
  have step := x.step (List.getElem?_eq_getElem live)
  obtain ⟨g,o,site,_,_⟩ := step.frame
  have check := sectionOK.line (Bool.and_eq_true_iff.mp path).2 (h.walk.inside lo hi live.le).1 below site
  have span := h.walk.bounds (k:=k+1) (by omega) hi live
  suffices b.allowOutside good (x.st (k+1)).pc from
    (Bool.or_eq_true_iff.mp this).resolve_left (fun bad => by
      have := of_decide_eq_true bad
      omega)
  rcases Bool.or_eq_true_iff.mp check with left | test
  · exact step.edge site ((Bool.or_eq_true_iff.mp left).resolve_left (by simp [pre]))
  cases g with
  | none =>
    cases o <;> try contradiction
    case bra dest =>
      rw [(x.branch start site rfl (on:=true) rfl live).1]
      exact test
  | some pair =>
    obtain ⟨d,pos⟩ := pair
    cases o <;> try contradiction
    case bra dest =>
      obtain ⟨mem,ok⟩ := Bool.and_eq_true_iff.mp test
      have read := h.holds lo hi.le live.le d (by change d ∈ b.live (x.st k).pc; simpa using mem)
      have cond : Guard.eval e (x.st k) (some (d,pos)) =
          some (((((b.view (x.st k).pc).form d).eval ρ) != 0) == pos) := by
        simp [Guard.eval,TState.val,read]
      rw [(x.branch start site rfl cond live).1]
      exact ok

theorem traverse {good : Nat → Bool} (path : b.paths e.code ρ t good)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) :
    good (x.st k).pc ∨ ∃ m, i ≤ m ∧ m < k ∧ good (x.st m).pc ∧ t ≤ (x.st m).pc := by
  induction k,lo using Nat.le_induction with
  | base => rw [h.start live]; exact .inl (Bool.and_eq_true_iff.mp path).1
  | succ k lo ih =>
    rcases ih (by omega) (by omega) with pre|⟨m,l,r,y,z⟩
    · rcases lt_or_ge (x.st k).pc t with lt | ge
      · exact .inl (h.next start path lo hi live lt pre)
      exact .inr ⟨k,lo,Nat.lt_succ_self _,pre,ge⟩
    exact .inr ⟨m,l,by omega,y,z⟩

theorem prior {keep : Nat → Bool} (must : b.required e.code ρ t keep)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) (past : t < (x.st k).pc) :
    ∃ m, i ≤ m ∧ m < k ∧ (x.st m).pc = t := by
  rcases h.traverse start must lo hi live with bad | ⟨m,l,r,ok,ge⟩
  · exact False.elim (past.not_ge (of_decide_eq_true (Bool.and_eq_true_iff.mp bad).1))
  exact ⟨m,l,r,le_antisymm (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1) ge⟩

omit start in
theorem only {g : Guard Nat} {o : Instr Nat} (line : e.code[t]? = some (g,o))
    (once : edges (fun q => q != t) e.code.length t g o)
    (lo : i ≤ u) (hi : v ≤ j) (live : v ≤ rs.length)
    (a : (x.st u).pc = t) (c : (x.st v).pc = t) : ¬ u < v := by
  intro lt
  have pos := h.mono lo (show u ≤ u+1 by omega) (le_trans lt hi) (le_trans lt live)
  have endAt := h.mono (le_trans lo (Nat.le_succ _)) lt hi live
  have same : (x.st (u+1)).pc = t := le_antisymm (endAt.trans_eq c) (a ▸ pos)
  have step := x.step (List.getElem?_eq_getElem (lt.trans_le live))
  have ne := step.edge (g:=g) (i:=o) (by rw [a]; exact line)
    (test:=fun q => q != t) (by rw [a]; exact once)
  simp [same] at ne

end Image
end Lachesis.Slice.Fragment
