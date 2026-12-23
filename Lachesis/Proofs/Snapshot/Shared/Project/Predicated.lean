import Proofs.Snapshot.Shared.Project.Calculate

/-!
# Using the result of a predicated instruction

An address computation with the same guard as its use need only
succeed when active. In particular inactive lanes can name nonexistent
ranks. Recover the guard backwards even on a later issued suffix,
then prove totality on that subset of lanes.
-/

namespace Lachesis.Project.Trace

open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} (x : Trace e rs)
    {p q g d j : Nat} {pos : Bool} {i : Instr Nat} {P : Nat → Prop}

theorem predicated (start : x.st 0 = e.start) (entry : e.entry = 0)
    (cert : Interval.check ⟨p+1,q,[d,g]⟩ e.code)
    (site : e.code[p]? = some (some (g,pos),i)) (plain : i.mask = none)
    (stable : g ∉ Instr.dsts i)
    (le : j ≤ rs.length) (lo : p < (x.st j).pc) (hi : (x.st j).pc ≤ q)
    (active : Guard.eval e (x.st j) (some (g,pos)) = some true)
    (compute : ∀ k, k < j → (x.st k).pc = p → Guard.eval e (x.st k) (some (g,pos)) = some true →
      Can e (x.st k) i ∧ ∀ r z, Took e (x.st k) i r z → ∃ n, z.regs d = some n ∧ P n) :
    ∃ n, (x.st j).regs d = some n ∧ P n := by
  obtain ⟨k,hk,pc,_,carry⟩ := Interval.source x cert (by rw [start]; exact entry) le lo hi
  have line : e.code[(x.st k).pc]? = some (some (g,pos),i) := by rwa [pc]
  have next := x.step (List.getElem?_eq_getElem (show k < rs.length by omega))
  obtain ⟨g',i',atK,_,preserve⟩ := Issued.frame next
  cases line.symm.trans atK
  have guard : Guard.eval e (x.st k) (some (g,pos)) = some true := by
    simpa only [Guard.eval,TState.val,carry g (by simp),preserve g stable] using active
  have hf := x.unfaulted start (by omega) line plain
  have ⟨can,post⟩ := compute k hk pc guard
  have ready : Ready e (x.st k) := Can.valid line guard hf can
  rw [carry d List.mem_cons_self]
  exact post _ _ (took line guard hf (ready.valid next))

omit [DecidableEq L] in
theorem mapping {s : State} {a b : Src Nat} {u v w : Nat}
    (ha : s.val e a = some u) (hb : s.val e b = some v) (hm : e.mapa u v = some w) (hw : P w) :
    Can e s (.mapa d a b) ∧
      ∀ r z, Took e s (.mapa d a b) r z → ∃ n, z.regs d = some n ∧ P n := by
  constructor
  · exact ⟨(),⟨[],[]⟩,(s.set d w).adv,by simp [Instr.step,ha,hb,hm]⟩
  · rintro r z ⟨⟨⟩,taken⟩
    simp only [Instr.step,ha,hb,hm,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at taken
    exact ⟨w,by rw [← taken.2]; simp [TState.adv,TState.set],hw⟩

end Lachesis.Project.Trace
