import Kernels.TopkMask.Spec
import Proofs.Exist.Launches
import Proofs.Kit.Safety

/-! # Prefixes of a stream

The admitted graph can cover all the instructions issued, or only the
events already done at a stall. In either case a thread event brings
with it all earlier stages. -/

namespace Lachesis.TopkMask
open Front Exec

structure History (S : Launches) where
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  contract : Contract S [text.program]
  accepts : S.Admits [text.program]
  issued : S.prog.Issued runs
  graph : S.prog.ExecutesUpTo runs X
  ok : X.Admitted
  earlier : ∀ {e t i k y}, X.ev e = .own t (t, i) k y → ∀ {m n j z},
    m < i ∨ m = i ∧ n < k → ownAt runs t m n j = some z →
      ∃ a, X.ev a = .own t (t, m) n z

namespace History
variable {S : Launches}

def of {runs} {E : Type} {X : Exec _ E} (hc : Contract S [text.program])
    (ha : S.Admits [text.program]) (hi : S.prog.Issued runs)
    (he : S.prog.Executes runs X) (hx : X.Admitted) : History S :=
  ⟨runs, E, X, hc, ha, hi, he.upTo, hx, fun _ _ _ _ _ _ hm => he.own_event hm⟩

/-- A hang requires admission only on the events already done.
Their earlier stages are done as well, so they have the same interface
to instruction and order proofs as a fully admitted prefix. -/
def done {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}} (hc : Contract S [text.program])
    (ha : S.Admits [text.program]) (hi : S.prog.Runs runs)
    (he : S.prog.Executes runs G) (hang : G.HangAt D R) (hp : G.RestrictsTo D X)
    (hx : X.Admitted) : History S := by
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  refine ⟨runs, _, X, hc, ha, hi.issued, he.performs bef hp, hx, ?_⟩
  intro e t i k y hy m n j z hlt hz
  obtain ⟨a, ha⟩ := he.own_event hz
  obtain ⟨_, _, _, _, ro, _⟩ := he
  have hd := bef a e.val e.property (Prog.po_own ro ha (hp.own_iff.mp hy) hlt)
  exact ⟨⟨a, hd⟩, hp.own_iff.mpr ha⟩

variable (H : History S)

include H in
theorem call (κ : Fin S.launches.length) : ∃ state, Call state κ.val S.launches[κ] := by
  obtain ⟨state, h⟩ := H.contract.2
  exact ⟨state, h _ _ (List.getElem?_eq_getElem κ.isLt)⟩

include H in
theorem program (κ : Fin S.launches.length) : S.launches[κ].d = text.program :=
  List.mem_singleton.mp (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1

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

end History
end Lachesis.TopkMask
