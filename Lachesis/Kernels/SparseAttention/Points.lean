import Kernels.SparseAttention.Performed
import Kernels.SparseAttention.ShieldStep

/-! # Checkpoints on a straight segment of the issued tape

Even a short prefix contains no competing offer. At the next meeting
there can be no answer from beyond it either, by monotonicity. -/

namespace Lachesis.SparseAttention.History
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m pc x y p : Nat} {r : Rec} {b : Regs}

/-- If we reach this point the register facts hold. No shorter prefix
can supply an operand at this or any later meeting count. -/
structure Point (H : History k d) (t : Thread k) (i pc m : Nat) (b : Regs) : Prop where
  state : i ≤ (H.runs t).length → H.Past t i → At (fun _ => True) (H.st t i) pc m b
  earlier : ∀ {j} {r : Rec} {l o a}, j < i → (H.runs t)[j]? = some r → H.Past t j →
    MeetR r l o a → (H.st t j).meets < m

theorem origin (H : History k d) (t : Thread k) : H.Point t 0 0 0 (startRegs t) :=
  ⟨fun _ _ => by rw [(H.st_tape t).zero]; exact H.setup.start t, fun lt => by omega⟩

namespace Point

theorem next {pc' m' : Nat} {b' : Regs} (h : H.Point t i pc m b)
    (mo : m ≤ m')
    (step : ∀ {r}, (H.runs t)[i]? = some r → At (fun _ => True) (H.st t i) pc m b →
      H.Here t i → At (fun _ => True) (H.st t (i+1)) pc' m' b')
    (le : ∀ {r l o a}, (H.runs t)[i]? = some r → At (fun _ => True) (H.st t i) pc m b →
      MeetR r l o a → m < m') :
    H.Point t (i+1) pc' m' b' := by
  constructor
  · intro hi hp
    exact step (List.getElem?_eq_getElem (by omega)) (h.state (by omega) (hp.mono (by omega))) hp.here
  intro j r l o a hj hr hp hx
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
  · exact lt_of_lt_of_le (h.earlier lt hr hp hx) mo
  · have hs := h.state (List.getElem?_eq_some_iff.mp hr).1.le hp
    rw [hs.mt]; exact le hr hs hx

theorem sel {b' : Regs} (h : H.Point t i pc m b) (hb : Keeps b b') :
    H.Point t i pc m b' := by
  refine ⟨fun hi hp => ?_, h.earlier⟩
  have a := h.state hi hp
  exact ⟨a.pc,a.mt,fun _ _ e => a.kn (Keeps.lookup hb e),trivial⟩

theorem quiet {pc' : Nat} {b' : Regs} (h : H.Point t i pc m b)
    (step : ∀ {r}, (H.runs t)[i]? = some r → At (fun _ => True) (H.st t i) pc m b →
      r = ⟨[],[]⟩ ∧ At (fun _ => True) (H.st t (i+1)) pc' m b') :
    H.Point t (i+1) pc' m b' := by
  refine h.next le_rfl (fun hr hs _ => (step hr hs).2) ?_
  rintro r l o a hr hs ⟨p,q,hx⟩
  rw [(step hr hs).1] at hx
  simp at hx

theorem alu {o : AluOp} {as : List (Src Reg)} {ns : List Nat} (h : H.Point t i pc m b)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.alu o x as))
    (hs : vals 0 b as = some ns) (ha : as.length = o.arity) (hu : o.unspec ns = none)
    (hw : o.apply ns = y) :
    H.Point t (i+1) (pc+1) m ((x,y)::b) := by
  refine h.quiet ?_
  intro r hr s
  have T := H.setup.ofText t
  obtain ⟨eq,e⟩ := Shield.next_alu ((H.st_tape t).next hr) (s.fetch T hp hc) (s.kn.opds T hs) ha hu
  rw [e,hw]
  exact ⟨eq,(s.set x y).next⟩

theorem at_offer {c w μ : Nat} {o : Offer} {ins : Offers} (h : H.Point t i pc m b)
    (hr : (H.runs t)[j]? = some r) (hx : MeetR r (.meet c w μ m) o ins) (hp : H.Past t j)
    (here : ∀ {r'}, (H.runs t)[i]? = some r' → At (fun _ => True) (H.st t i) pc m b →
      ∃ l o' ins', MeetR r' l o' ins') :
    j = i ∧ At (fun _ => True) (H.st t j) pc m b := by
  obtain ⟨_,he⟩ := H.count hr hx
  have eq := (Loc.meet.inj he).2.2.2
  have le : i ≤ j := by
    by_contra! lt
    exact (Nat.lt_irrefl _ ((h.earlier lt hr hp hx).trans_eq eq))
  have len := (List.getElem?_eq_some_iff.mp hr).1
  have hs := h.state (by omega) (hp.mono le)
  obtain ⟨_,_,_,ho⟩ := here (List.getElem?_eq_getElem (i := i) (by omega)) hs
  have hj := H.once hr (List.getElem?_eq_getElem (by omega)) hx ho (eq.symm.trans hs.mt.symm)
  subst j
  exact ⟨rfl,hs⟩

end Point

theorem same_offer (H : History k d) {l o o' ins ins'} (hr : (H.runs t)[i]? = some r)
    (hx : MeetR r l o ins) (hy : MeetR r l o' ins') : o = o' := by
  obtain ⟨p,q,hx⟩ := H.sent hr hx
  obtain ⟨p',q',hy⟩ := H.sent hr hy
  have h := H.issued.2.1 _ _ _ _ _ _ _ hx (env k d t).lane
  exact Option.some.inj (((h o).mpr ⟨t,i,p,q,ins,hx,rfl⟩).symm.trans
    ((h o').mpr ⟨t,i,p',q',ins',hy,rfl⟩))

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Point.at_offer
