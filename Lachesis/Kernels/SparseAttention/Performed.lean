import Kernels.SparseAttention.MeetHistory

/-! # Performed meetings

Following GatedDelta.TruthMate. Before a performed warp wait, the suppliers
of all issued offers at the same count have performed every earlier
record. This includes waits in the restriction at a stall. -/

namespace Lachesis.SparseAttention
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t t' : Thread k} (H : History k d) {i i' : Nat} {r r' : Rec}
theorem own_at {t : Thread k} {rs : Thread k → List Rec} (hr : (rs t)[i]? = some r) {p q : Nat} : ownAt rs t i p q = (r.own[p]?).bind (·[q]?) := by
  simp [ownAt, hr]

namespace History

theorem sent (hr : (H.runs t)[i]? = some r) {l o ins} (hx : MeetR r l o ins) :
    ∃ p q, ownAt H.runs t i p q = some (.meet l o ins) := by
  obtain ⟨p, q, hx⟩ := hx
  exact ⟨p, q, by rw [own_at hr]; exact hx⟩

theorem got {p q l o ins} (hx : ownAt H.runs t i p q = some (.meet l o ins)) : ∃ r, (H.runs t)[i]? = some r ∧ MeetR r l o ins := by
  obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
  exact ⟨r, hr, p, q, hx⟩

def Past (t : Thread k) (n : Nat) : Prop := ∀ j < n, H.Here t j

theorem count {l o ins} (hr : (H.runs t)[i]? = some r) (hx : MeetR r l o ins) :
    ∃ μ, l = .meet t.1 (wp t) μ (H.st t i).meets := by
  obtain ⟨μ,_,h⟩ := (next_meets ((H.st_tape t).next hr)).2 _ _ _ hx
  exact ⟨μ,h⟩

theorem counts (hr : (H.runs t)[i]? = some r) (h : ∃ l o ins, MeetR r l o ins) :
    (H.st t (i+1)).meets = (H.st t i).meets + 1 := by
  rw [(next_meets ((H.st_tape t).next hr)).1,ite_eq_left h]

theorem monotone {j : Nat} (lt : i ≤ j) (hj : j ≤ (H.runs t).length) :
    (H.st t i).meets ≤ (H.st t j).meets := by
  induction j, lt using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
    rw [(next_meets ((H.st_tape t).next h)).1]
    exact (ih (by omega)).trans (Nat.le_add_right ..)

/-- A lane has one offer at a count. -/
theorem once (hr : (H.runs t)[i]? = some r) (hr' : (H.runs t)[i']? = some r') {l o ins l' o' ins'} (hx : MeetR r l o ins) (hx' : MeetR r' l' o' ins')
    (hm : (H.st t i).meets = (H.st t i').meets) : i = i' := by
  have key : ∀ {i i' : Nat} {r r' : Rec} {l o ins}, (H.runs t)[i]? = some r → (H.runs t)[i']? = some r' → MeetR r l o ins → (H.st t i).meets = (H.st t i').meets → ¬i < i' := by
    intro i i' r r' l o ins hr hr' hx hm hlt
    have h1 := H.counts hr ⟨_, _, _, hx⟩
    have h2 := H.monotone (i := i + 1) (j := i') hlt (List.getElem?_eq_some_iff.1 hr').1.le
    omega
  rcases lt_trichotomy i i' with h | h | h
  · exact (key hr hr' hx hm h).elim
  · exact h
  · exact (key hr' hr hx' hm.symm h).elim

variable {u : Thread k} {j m n : Nat} {s : Rec}
theorem past_of {e : H.E} {p x} (he : H.X.ev e = .own t (t, i) p x) : H.Past t i :=
  fun _ hj _ hm _ _ _ hz => H.earlier he (.inl (by omega)) hz

variable {H} in
theorem Past.mono (h : H.Past t n) (le : m ≤ n) : H.Past t m := fun j hj => h j (by omega)

variable {H} in
theorem Past.here (h : H.Past t (i + 1)) : H.Here t i := h i (by omega)

variable {H} in
theorem Here.past (h : H.Here t i) : H.Past t (i + 1) := fun _ hj => h.mono (by omega)

theorem mate {e : H.E} {p sem x} (wait : H.X.ev e = .own t (t, i) p (.acc ⟨[.meet t.1 (wp t) full m], .read sem (.wait (.reached 32)) x⟩))
    (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ j s, (H.runs u)[j]? = some s ∧ (∃ o ins, MeetR s (.meet t.1 (wp t) full m) o ins) ∧ (H.st u j).meets = m ∧ H.Past u j ∧
      ∃ e p y, H.X.ev e = .own u (u, j) p y := by
  have single : d.paired = false := by rw [H.setup.program]; rfl
  have mask : ∀ q : Fin 32, full.testBit q = true := by decide
  rw [← H.setup.peers t] at wait
  obtain ⟨z, -, -, a, ⟨j, p, sm, y, ha, q, o, ins, hm⟩, -⟩ := Warp.joined (.unpaired single) H.issued.1 H.graph H.covered H.ok wait (u := u) (by rw [hc]) hw (mask _)
  obtain ⟨s, hs, hx⟩ := H.got hm
  exact ⟨j, s, hs, ⟨o, ins, hx⟩, (Loc.meet.inj (H.count hs hx).choose_spec).2.2.2.symm, H.past_of ha, a, p, _, ha⟩

/-- In what is done where all wait nothing failed. -/
theorem clean_of (h : ∀ {e t q p}, H.X.ev e ≠ .own t q p .fail) (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) : r.fails = false := by
  by_contra hf
  obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.mp (by simpa using hf)
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 h2
  obtain ⟨e, he⟩ := hh i le_rfl (p := p) (q := q) (z := .fail) (by rw [own_at hr, hp]; exact hq)
  exact h he

/-- A condition on a lane before its offer suffices. -/
def PastOffers (t : Thread k) (m : Nat) (P : Fin 32 → Offer → Prop) : Prop :=
  ∀ {u : Thread k} {j : Nat} {r : Rec} {o : Offer} {ins : Offers},
    (H.runs u)[j]? = some r → MeetR r (.meet t.1 (wp t) full m) o ins →
    H.Past u j → P (env k d u).lane o

variable {H} {P : Fin 32 → Offer → Prop}

theorem PastOffers.all (off : H.PastOffers t m P)
    (prior : ∀ {u : Thread k} {j : Nat} {r : Rec} {o : Offer} {ins : Offers},
      (H.runs u)[j]? = some r → MeetR r (.meet t.1 (wp t) full m) o ins → H.Past u j) :
    H.OffersAt t m P := by
  intro u i p j o ins h
  obtain ⟨r,hr,hx⟩ := H.got h
  exact off hr hx (prior hr hx)

theorem PastOffers.wait (off : H.PastOffers t m P) {e : H.E} {p sem x}
    (hw : H.X.ev e = .own t (t,i) p (.acc ⟨[.meet t.1 (wp t) full m], .read sem (.wait (.reached 32)) x⟩)) :
    H.OffersAt t m P := by
  refine off.all ?_
  intro u j r o ins hr hx
  obtain ⟨μ,h⟩ := H.count hr hx
  obtain ⟨hc,hw',-,hm⟩ := Loc.meet.inj h
  obtain ⟨j',r',hy,⟨_,_,hz⟩,hm',hp,_⟩ := H.mate hw (u := u) (Fin.ext hc.symm) hw'.symm
  rw [H.once hr hy hx hz (hm.symm.trans hm'.symm)]
  exact hp

theorem PastOffers.record (off : H.PastOffers t m P) {pc arg : Nat} {ord : Bool}
    {pre tail : List (List (Ev Loc))} {ok present : Bool} {v : Told}
    (at_ : (H.runs t)[i]? = some r)
    (own : r.own = pre ++ (Tree.meetRecord t m pc arg ord ok tail present v).own)
    (here : H.Here t i)
    (site : ∀ q o, P q o → o.site = pc)
    (agree : (∀ q o, v.ins q = some o → P q o) → ok = true)
    (passed : r.fails = false → (Tree.meetRecord t m pc arg ord ok tail present v).fails = false) :
    v.ins.all (·.site == pc) = true ∧ ok = true ∧ ∀ q, ∃ o, v.ins q = some o ∧ P q o := by
  suffices H.OffersAt t m P from this.record (here i le_rfl) at_ own site agree
  rcases H.whole with all | clean
  · refine off.all ?_
    intro u j s o ins hs hx n hn a ha p q y hy
    exact all hy
  obtain ⟨hs,hok,-⟩ := Tree.meetRecord_ok (passed (H.clean_of clean at_ here))
  have wait : ownAt H.runs t i (pre.length+1) 0 =
      some (.acc ⟨[.meet t.1 (wp t) full m],.read (if ord then .strong .acquire .cta else .weak)
        (.wait (.reached 32)) (v.own 1)⟩) := by
    rw [own_at at_,own,hok,List.getElem?_append_right (Nat.le_succ _),
      show pre.length.succ - pre.length = 1 by omega]
    exact Tree.meetRecord_wait hs
  obtain ⟨e,h⟩ := here i le_rfl wait
  intro u i p j o ins sent
  exact off.wait h sent

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.PastOffers.record
