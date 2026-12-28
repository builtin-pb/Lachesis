import Kernels.MoeDispatch.Launch.Host
import Kernels.MoeDispatch.Results
import Kernels.AllReduce.Ring.Bytes
import Proofs.Exist.Launches
import Proofs.Kit.Safety

/-! # The part of an execution seen so far

As in `TopkMask.History`, the same argument serves for a prefix, a whole run and the completed events of a putative stall. The last case needs closure under earlier stages of a thread and under ordinary reads at the same stage. The other seven ranks need not be at the same call. -/

namespace Lachesis.Dispatch
open Front Exec

export AllReduce (globalBytes)

structure History (S : Launches) (C : Calls) where
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  contract : Hosted C S
  accepts : S.Admits programs
  issued : S.prog.Issued runs
  graph : S.prog.ExecutesUpTo runs X
  ok : X.Admitted
  earlier : ∀ {e t i k y}, X.ev e = .own t (t, i) k y → ∀ {m n j z},
    m < i ∨ m = i ∧ n < k → ownAt runs t m n j = some z →
      ∃ a, X.ev a = .own t (t, m) n z
  read_stage : ∀ {e t i k y}, X.ev e = .own t (t,i) k y → ∀ {j l v},
    ownAt runs t i k j = some (.acc ⟨l,.read .weak .ret v⟩) →
      ∃ a, X.ev a = .own t (t,i) k (.acc ⟨l,.read .weak .ret v⟩)

namespace History
variable {S : Launches} {C : Calls}

def of {runs} {E : Type} {X : Exec _ E} (hc : Hosted C S)
    (ha : S.Admits programs) (hi : S.prog.Issued runs)
    (he : S.prog.Executes runs X) (hx : X.Admitted) : History S C :=
  ⟨runs, E, X, hc, ha, hi, he.upTo, hx, fun _ _ _ _ _ _ hm => he.own_event hm,
    fun _ _ _ _ hm => he.own_event hm⟩

def done {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hc : Hosted C S)
    (ha : S.Admits programs) (hi : S.prog.Runs runs)
    (he : S.prog.Executes runs G) (hang : G.HangAt D R) (hp : G.RestrictsTo D X)
    (hx : X.Admitted) : History S C := by
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  refine ⟨runs, _, X, hc, ha, hi.issued, he.performs bef hp, hx, ?_, ?_⟩
  · intro e t i k y hy m n j z hlt hz
    obtain ⟨a, ha⟩ := he.own_event hz
    obtain ⟨_, _, _, _, ro, _⟩ := he
    have hd := bef a e.val e.property (Prog.po_own ro ha (hp.own_iff.mp hy) hlt)
    exact ⟨⟨a, hd⟩, hp.own_iff.mpr ha⟩
  -- A missing event must wait or follow a wait. Neither can split a vector read.
  intro e t i k y hy j l v hz
  have ey := hp.own_iff.mp hy
  obtain ⟨f,ef⟩ := he.own_event hz
  have held := hang.2.1.1.1 e.val ⟨_,_,_,_,ey⟩ e.property
  simp only [cluOf,ctaOf,thOf,ey] at held
  have prior (w) (po : G.po w f) : G.po w e.val := by
    obtain ⟨u,r,q,n,m,x,y',hw,hf,h⟩ := po
    cases ef.symm.trans hf
    exact ⟨_,_,_,_,_,_,_,hw,ey,h⟩
  suffices D f from ⟨⟨f,this⟩,hp.own_iff.mpr ef⟩
  by_contra bad
  rcases (hang.2.1.2 f ⟨_,_,_,_,ef⟩).mp bad with ⟨_,w,wait,rfl|po⟩ | ⟨u,thu,other⟩
  · have hb := wait.2.1
    simp [blocks,acc?,ef,Op.blocks] at hb
  · exact wait.1 (bef _ _ e.property (prior w po))
  · simp only [thOf,ef,Option.some.injEq] at thu
    subst u
    rcases other with ⟨_,w,t',wf,ne,rfl|po⟩|⟨no,_⟩
    · simp [WaitsFor,IsStart,ef] at wf
    · exact (hang.2.1.2 e.val ⟨_,_,_,_,ey⟩ |>.mpr
        (.inr ⟨_,by simp [thOf,ey],.inl ⟨held,w,t',wf,ne,.inr (prior w po)⟩⟩)) e.property
    · exact no held

variable (H : History S C)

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
end Lachesis.Dispatch
