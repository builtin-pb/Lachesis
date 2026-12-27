import Kernels.GatedDelta.ScriptOf
import Kernels.GatedDelta.JournalOfWalks
import Kernels.GatedDelta.Truth

/-! # The scene of every execution

Each lane names at each meeting what its script says, so every thread
follows its script. With the journals this is a `Scene`. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol
variable {k : KLaunch} {d : KDecoded} {H : History k d}

namespace Paths
variable {P : Paths k d} {t : Thread k}

/-- An execution with all its events stops short in no thread. -/
theorem Halt.whole (h : P.Halt H t) (he : (k.prog d).Executes H.runs H.X) : h.pre = H.runs t := by
  rcases h.stop with ⟨e,-⟩ | ⟨_,_,_,_,_,_,_,_,no⟩
  · rw [h.runs,e,List.append_nil]
  · exact (no (.all he _ _)).elim

/-- The threads of an execution with all its events, each at the end of its text if the run is complete. -/
theorem Checked.halts (hc : P.Checked H) (he : (k.prog d).Executes H.runs H.X) : ∃ h : ∀ t, P.Halt H t, (k.prog d).Complete H.runs → ∀ t, (h t).last = .done := by
  by_cases done : (k.prog d).Complete H.runs
  · choose s hs using hc.whole he done
    exact ⟨fun t => ⟨H.runs t,[],by simp,(s t).tags,_,_,(s t).path,(s t).bounded,fun i _ => .all he _ _,.inl ⟨rfl,(s t).can⟩⟩,fun _ => hs⟩
  · exact ⟨fun t => (hc.halt t).some,fun h => (done h).elim⟩

end Paths

/-- What the threads of a scene have still to do at each record. -/
structure Scene.Books (σ : Scene H) where
  halt : ∀ t, (walks H.setup).toPaths.Halt H t
  L : Paths.Ledger halt (ahead (dueOf k))
  tags : ∀ t, (halt t).tags = σ.tags t
  whole : ∀ t, (halt t).pre = H.runs t
  over : (k.prog d).Complete H.runs → ∀ t, (halt t).last = .done
  /-- The warps' barriers stand where the labels say. -/
  said : ∀ t, Tree.Labelled (saidOf k t.1 (wp t)) (σ.lines t) (σ.tags t) (σ.spot t) 0

theorem scene (H : History k d) (he : (k.prog d).Executes H.runs H.X) : ∃ σ : Scene H, σ.lines = scriptOf ∧ (∀ c, (σ.J c).Joined) ∧
    ((k.prog d).Complete H.runs → ∀ {t r s}, (σ.lines t)[r]? = some s → ¬s.Loose → r < σ.spot t (σ.tags t).length) ∧ Nonempty σ.Books := by
  classical
  have hc : (walks H.setup).toPaths.Checked H := (walks H.setup).checked H
  obtain ⟨halt,finished⟩ := hc.halts he
  obtain ⟨L⟩ := Paths.Halt.ledger halt (walks_kept H.setup).root
  have pre (t : Thread k) : (halt t).pre = H.runs t := (halt t).whole he
  have path (t : Thread k) := (halt t).path
  have here (t : Thread k) (i : Nat) : H.Here t i := .all he _ _
  have recd (t : Thread k) {i : Nat} {x : Tree.Item} (hx : (halt t).tags[i]? = some (some x)) : (H.runs t)[i]? = some x.recd := by
    rw [← pre t]
    have R := Tree.records (path t)
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [← R.1] at lt
    rcases R.2 i _ (List.getElem?_eq_getElem lt) with ⟨h,-⟩ | ⟨x',h,e,-⟩
    · cases hx.symm.trans h
    · obtain rfl := Option.some.inj (Option.some.inj (hx.symm.trans h))
      rw [e]; exact List.getElem?_eq_getElem lt
  -- the item of a record of which there is an event
  have at_ {t : Thread k} {i p j : Nat} {z} (h : ownAt H.runs t i p j = some z) : ∃ x, L.At t i x ∧ (halt t).tags[i]? = some (some x) ∧ z ∈ x.recd.own.flatten := by
    obtain ⟨e,hev⟩ := he.own_event h
    obtain ⟨_,_,x,hi,hx,hy,-⟩ := L.own hev
    obtain rfl := (Prod.mk.inj hi).2
    obtain ⟨st,h1,h2⟩ := Option.bind_eq_some_iff.mp hy
    exact ⟨x,hx,(hx.mark (here _ _)).2.1,List.mem_flatten.mpr ⟨st,List.mem_of_getElem? h1,List.mem_of_getElem? h2⟩⟩
  have known (t : Thread k) : ∀ {i : Nat} {x : Tree.Item}, (halt t).tags[i]? = some (some x) → x.act.meets = 1 → ∀ y, (saidOf k t.1 (wp t))[x.m-0]? = some y →
      ∀ q o, x.told.ins q = some o → y.Says (wp t) q o := by
    intro i x hx one y hy q o ho
    obtain ⟨-,h⟩ := (spells H.setup t).names (path t) hx one
    obtain ⟨⟨l,o0,mem⟩,-⟩ := h y hy
    obtain ⟨st,h1,h2⟩ := List.mem_flatten.mp mem
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp h1
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h2
    have hr : (H.runs t)[i]? = some x.recd := recd t hx
    have sent : ownAt H.runs t i p j = some (.meet l o0 x.told.ins) := by simp only [ownAt,hr,Option.bind_some,hp]; exact hj
    obtain ⟨x1,X1,tag,mem1⟩ := at_ sent
    obtain rfl := Option.some.inj (Option.some.inj (hx.symm.trans tag))
    obtain ⟨t',i',p',j',_,h',lane⟩ := (H.issued.2.1 _ _ _ _ _ _ _ sent q o).mp ho
    obtain ⟨x2,X2,tag2,mem2⟩ := at_ h'
    have e := (X1.meets mem1).1.symm.trans (X2.meets mem2).1
    simp only [Loc.meet.injEq] at e
    obtain ⟨c,w,-,m⟩ := e
    have c : t.1 = t'.1 := Fin.ext c
    obtain ⟨-,h2⟩ := (spells H.setup t').names (path t') tag2 (X2.meets mem2).2.1
    have := (h2 y (by rw [← m,← c,← w]; exact hy)).2 mem2
    rw [← w] at this
    have q' : q = ⟨ln t',Nat.mod_lt _ (by decide)⟩ := by rw [← lane]; rfl
    rwa [q']
  have pl (t : Thread k) := Tree.placed (path t) (spells H.setup t) (known t)
  choose f hf said fin using pl
  let J c := Paths.Halt.journal halt (walks_kept H.setup) c
  refine ⟨{ tags := fun t => (halt t).tags, lines := scriptOf, spot := f, sorted := ordered H.setup, size := fun t => ?_, item := fun {t i x} hx => ?_, still := fun {t i} hx => ?_,
            here := fun h => he.own_event h, placed := hf, J := J, xs := fun _ _ => rfl, sound := fun c => Paths.Halt.sound halt (walks_kept H.setup) c, ticks := fun t => ?_ },rfl,fun c => Paths.Halt.joined halt (walks_kept H.setup) c,?_,⟨⟨halt,L,fun _ => rfl,pre,finished,said⟩⟩⟩
  · rw [← pre t]; exact (Tree.records (path t)).1.symm
  · exact recd t hx
  · rw [← pre t]
    have R := Tree.records (path t)
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [← R.1] at lt
    rcases R.2 i _ (List.getElem?_eq_getElem lt) with ⟨-,e⟩ | ⟨x',h,-⟩
    · rw [← e]; exact List.getElem?_eq_getElem lt
    · cases hx.symm.trans h
  · rw [marks H.setup]
    exact congrArg _ (by unfold elected; exact decide_eq_decide.mpr eq_comm)
  · intro done t r s hs hl
    exact fin t (finished done t) hs hl

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.scene
