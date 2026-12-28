import Kernels.SpeculativeTree.Stream
import Proofs.Exist.Launches
import Proofs.Kit.Safety
import Proofs.Kit.Warp.Sites

/-! # The part of an execution seen so far

As in `TopkMask.History`, the same argument serves for a prefix, a whole run and the completed events of a putative stall. The last case needs closure under earlier stages of a thread. -/

namespace Lachesis.SpeculativeTree
open Front Exec

/-- Syntactic checks used before following any one instruction path. -/
structure Checked (ds : List KDecoded) : Prop where
  direct : ∀ d ∈ ds, d.body.all (fun p => match p.2 with
    | .tryCancel .. => false | .exit => p.1.isNone | _ => true) = true
  layout : ∀ d ∈ ds, (d.params.map (·.name)).Nodup ∧
    ∀ p ∈ d.params, ∀ v ∈ d.params, v.name = p.name ∨
      v.base + v.size ≤ p.base ∨ p.base + p.size ≤ v.base
  params : ∀ d ∈ ds, d.paired = false ∧ (d.V.vars.map (·.name)).Nodup ∧
    d.body.all (fun p => !Warp.writesParam p.2)

structure History (S : Launches) (ds : List KDecoded) (n : Nat) (calls : Nat → Batch) where
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  stream : Stream S ds n calls
  checked : Checked ds
  accepts : S.Admits ds
  issued : S.prog.Issued runs
  graph : S.prog.ExecutesUpTo runs X
  ok : X.Admitted
  earlier : ∀ {e t i k y}, X.ev e = .own t (t, i) k y → ∀ {m n j z},
    m < i ∨ m = i ∧ n < k → ownAt runs t m n j = some z →
      ∃ a, X.ev a = .own t (t, m) n z

namespace History
variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}

def of {runs} {E : Type} {X : Exec _ E} (hc : Stream S ds n calls) (hd : Checked ds)
    (ha : S.Admits ds) (hi : S.prog.Issued runs)
    (he : S.prog.Executes runs X) (hx : X.Admitted) : History S ds n calls :=
  ⟨runs, E, X, hc, hd, ha, hi, he.upTo, hx, fun _ _ _ _ _ _ hm => he.own_event hm⟩

def done {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hc : Stream S ds n calls) (hd : Checked ds)
    (ha : S.Admits ds) (hi : S.prog.Runs runs)
    (he : S.prog.Executes runs G) (hang : G.HangAt D R) (hp : G.RestrictsTo D X)
    (hx : X.Admitted) : History S ds n calls := by
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  refine ⟨runs, _, X, hc, hd, ha, hi.issued, he.performs bef hp, hx, ?_⟩
  intro e t i k y hy m n j z hlt hz
  obtain ⟨a, ha⟩ := he.own_event hz
  obtain ⟨_, _, _, _, ro, _⟩ := he
  have hd := bef a e.val e.property (Prog.po_own ro ha (hp.own_iff.mp hy) hlt)
  exact ⟨⟨a, hd⟩, hp.own_iff.mpr ha⟩

variable (H : History S ds n calls)

theorem own {e : H.E} {t q k x} (he : H.X.ev e = .own t q k x) :
    ∃ i j, q = (t, i) ∧ ownAt H.runs t i k j = some x := by
  obtain ⟨_, _, _, hn, _⟩ := H.graph
  obtain ⟨i, j, rfl, _, hm⟩ := Prog.own_name hn he
  exact ⟨i, j, rfl, hm⟩

theorem po {a b : H.E} {t i m k n x y}
    (ha : H.X.ev a = .own t (t, i) k x) (hb : H.X.ev b = .own t (t, m) n y)
    (h : i < m ∨ i = m ∧ k < n) : H.X.po a b := by
  obtain ⟨_, _, _, _, ro, _⟩ := H.graph
  exact Prog.po_own ro ha hb h

theorem launch (t : S.Thread) : H.X.launchOf t = t.1.val := by
  obtain ⟨_, _, _, _, _, hc, hl, _⟩ := H.graph
  unfold launchOf
  rw [hc, hl]
  rfl

include H in
theorem admits (κ : Fin S.launches.length) : S.launches[κ].ℓ.Admits S.launches[κ].d :=
  (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).2.1

/-- Every stage actually issued by this thread belongs to the admitted part. -/
def Present (t : S.Thread) : Prop :=
  ∀ ⦃i k j x⦄, ownAt H.runs t i k j = some x → ∃ e, H.X.ev e = .own t (t,i) k x

end History
end Lachesis.SpeculativeTree
