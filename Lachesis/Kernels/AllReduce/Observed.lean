import Kernels.AllReduce.Entry

/-! # Observing a thread's path

An event in a history picks out one of the recorded steps. Conversely every earlier stage of that path is in the history too. This applies to the completed part of a stall even if the thread has issued other, later stages. -/

namespace Lachesis.AllReduce
open Front Exec

def Record.Has (r : Record) (k : Nat) (x : Ev Location) : Prop :=
  ∃ j : Nat, (r.own[k]?).bind (·[j]?) = some x

theorem Record.Has.mem {r : Record} {k : Nat} {x : Ev Location} (h : r.Has k x) :
    ∃ s ∈ r.own, x ∈ s := by
  obtain ⟨_,h⟩ := h
  obtain ⟨s,hs,hx⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hx⟩

theorem Record.Has.ne {r : Record} {k : Nat} {x : Ev Location} (h : r.Has k x) :
    r ≠ ⟨[],[]⟩ := by
  rintro rfl
  obtain ⟨_,hm,_⟩ := h.mem
  contradiction

theorem Record.Has.singleton {x y : Ev Location} {k : Nat} (h : Record.Has ⟨[[y]],[]⟩ k x) :
    k = 0 ∧ x = y := by
  obtain ⟨_|a,h⟩ := h <;> cases k <;> simp at h
  exact ⟨rfl,h.symm⟩

namespace History.Prefix

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    (P : H.Prefix t) {a b i j k m n : Nat} {x y : Ev Location} {r : Record} {e : H.E}
    {rs : Actions}

theorem upper (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs) : P.cut ≤ n := by
  by_contra! lt
  apply P.running n lt
  rw [Exited,path.here.pc,List.getElem?_eq_none (by omega)]

theorem event (hi : i < P.cut) (hr : P.recd i = r) (hx : r.Has k x) :
    ∃ j, ownAt H.runs t i k j = some x := by
  obtain ⟨j,hj⟩ := hx
  exact ⟨j,by simp only [ownAt,P.agree i hi,hr,Option.bind_some,hj]⟩

theorem earlier (ha : P.Aligned) (he : H.X.ev e = .own t (t,i) k x)
    (hr : P.recd a = r) (hy : r.Has b y) (lt : a < i ∨ a = i ∧ b < k) :
    ∃ u, H.X.ev u = .own t (t,a) b y := by
  have := P.seen ha he
  obtain ⟨_,hm⟩ := P.event (by omega : a < P.cut) hr hy
  exact H.earlier he lt hm

theorem record (ha : P.Aligned) (he : H.X.ev e = .own t (t,i) k x)
    (path : P.toTrack.Path a b rs) (lo : a ≤ i) (hi : i < b) :
    (i,P.recd i) ∈ rs ∧ Record.Has (P.recd i) k x := by
  have step : Record.Has (P.recd i) k x := P.own ha he
  exact ⟨(path.at_step lo hi).2.resolve_left step.ne,step⟩

theorem observed (ha : P.Aligned) (he : H.X.ev e = .own t (t,i) k x)
    (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs) :
    (i,P.recd i) ∈ rs ∧ Record.Has (P.recd i) k x :=
  P.record ha he path.path (Nat.zero_le _) ((P.seen ha he).trans_le (P.upper path))

end History.Prefix
end Lachesis.AllReduce
