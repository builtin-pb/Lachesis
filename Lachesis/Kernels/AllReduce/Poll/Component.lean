import Kernels.AllReduce.Poll.Result

/-! # The individual events in a poll -/

namespace Lachesis.AllReduce.Poll
open Front

def marker := Cond.cmp .eq 32 false (2^31) true

variable {n q w k l : Nat} {mem : Bytes} {r : Record} {x : Ev Location}

theorem vector_at (mem : Bytes) (q : Nat) (u : Told) (hw : w < 4) :
    ((vector mem q u).own[0]?).bind (·[w]?) =
      some (.acc ⟨mem q w,.read (.strong .relaxed .sys) .ret (u.own w)⟩) := by
  interval_cases w <;> rfl

theorem spin_at (ls : List Location) (u : Told) :
    ((spinRead ls u).own[1]?).bind (·[0]?) =
      some (.acc ⟨ls,.read (.strong .relaxed .sys) (.wait marker) (u.own 1)⟩) := rfl

theorem Action.component (h : Action n mem r)
    (hit : (r.own[k]?).bind (·[l]?) = some x) :
    ∃ q < n, ∃ w < 4, ∃ use v,
      x = .acc ⟨mem q w,.read (.strong .relaxed .sys) use v⟩ ∧
      (use = .ret ∨ use = .test marker ∨ use = .wait marker) := by
  rcases h with ⟨q,hq,u,rfl⟩ | ⟨q,hq,w,hw,u,rfl⟩
  · cases k with
    | succ k => simp [vector,readVec] at hit
    | zero =>
      obtain ⟨s,hs,hl⟩ := Option.bind_eq_some_iff.mp hit
      have len : s.length = 4 := by
        obtain rfl := (Option.some.inj hs).symm
        rfl
      have lt : l < 4 := len ▸ (List.getElem?_eq_some_iff.mp hl).1
      exact ⟨q,hq,l,lt,_,_,Option.some.inj (hit.symm.trans (vector_at _ _ _ lt)),.inl rfl⟩
  · refine ⟨q,hq,w,hw,?_⟩
    rcases k with _|_|k <;> cases l <;> simp [spinRead] at hit
    · exact ⟨_,_,hit.symm,.inr (.inl rfl)⟩
    · exact ⟨_,_,hit.symm,.inr (.inr rfl)⟩

end Lachesis.AllReduce.Poll
