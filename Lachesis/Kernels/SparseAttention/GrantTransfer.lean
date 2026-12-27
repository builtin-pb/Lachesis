import Kernels.SparseAttention.GrantRule

/-! # Changes to the transfer state and barrier count -/

namespace Lachesis.SparseAttention.Grant.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {n pc a : Nat} {s : Stage}
    {b : Bool} {u : Told} {next : Told → Pick → Tree}

theorem transfer {accesses : Told → List (Access Loc Nat .unit)} {check : Told → Pick → Prop}
    (pos : 0 < n) (ok : ∀ x, s = .waiting x → x = b)
    (more : ∀ u v, Checks t.1 n (.waiting b) (next u v)) :
    Checks t.1 n s (.ask (Tree.transfer t pc a (if b then .tcSt else .tcLd)
      accesses check) next) := by
  refine .step (fun h => (h rfl).elim) ?_ more
  rintro j u v _ rfl
  refine ⟨?_,?_,?_,fun _ _ => rfl,?_,fun _ _ no => by cases no⟩
  · rintro x ⟨l,h⟩
    cases l
    · cases b <;> cases x <;> first | exact ⟨pos,rfl⟩ | cases h
    · cases h
  · rintro ⟨_,_,h⟩
    unfold Tree.meetRecord at h
    split_ifs at h <;> cases h
  · intro _ _ h
    have e := h.1
    unfold Tree.meetRecord at e
    split_ifs at e <;> cases e
  · intro _ x eq
    rw [← ok x eq,eq]
    exact .inl rfl

theorem load {ls : List Loc} {check : Told → Pick → Prop}
    (pos : 0 < n) (ok : ∀ x, s = .waiting x → x = false)
    (more : ∀ u v, Checks t.1 n (.waiting false) (next u v)) :
    Checks t.1 n s (.ask (Tree.tcRead t pc a ls check) next) :=
  transfer (b := false) pos ok more

theorem write {ls : List Loc} {xs : List Nat} (pos : 0 < n)
    (more : Checks t.1 n (.waiting true) q) :
    Checks t.1 n .ready (Tree.tcStore t pc a ls xs q) :=
  transfer (b := true) pos (by nofun) (fun _ _ => more)

theorem complete (more : Checks t.1 n .ready q) :
    Checks t.1 n (.waiting b) (Tree.tcWait t pc b q) := by
  refine .step (fun h => (h rfl).elim) ?_ (fun _ _ => more)
  rintro j u v _ rfl
  refine ⟨?_,?_,?_,fun _ _ => rfl,?_,fun _ _ no => by cases no⟩
  · rintro x ⟨l,h⟩
    unfold Tree.meetRecord at h
    split at h <;> rcases l with _|_|l <;> cases h
  · rintro ⟨_,_,h⟩
    unfold Tree.meetRecord at h
    split at h <;> cases h
  · intro _ _ h
    have e := h.1
    unfold Tree.meetRecord at e
    split at e <;> cases e
  · intro good x eq
    cases eq
    right
    rw [(Tree.meetRecord_ok good).2.2.2]
    exact ⟨rfl,rfl⟩

theorem finish (more : Checks t.1 n .clean q) :
    Checks t.1 n .ready (Tree.fence .tcBefore q) := by
  refine .step (fun h => (h rfl).elim) ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨?_,?_,?_,fun _ _ => rfl,?_,fun _ _ _ => rfl⟩
  · rintro _ ⟨l,h⟩; cases l <;> cases h
  · rintro ⟨_,_,h⟩; cases h
  · intro _ _ h; cases h.1
  · intro _ _ h; cases h

theorem bar (guard_ : n = 0 → s = .clean) (more : Checks t.1 n s q) :
    Checks t.1 (n+1) s (Tree.bar t pc .all q) := by
  refine .step (fun h => (h rfl).elim) ?_ (fun _ _ => more)
  rintro j u v _ rfl
  refine ⟨?_,?_,fun _ _ _ => ⟨rfl,fun eq => guard_ (by omega)⟩,?_,
    fun _ _ _ => .inl rfl,fun _ h e => (h e).elim⟩
  · rintro x ⟨l,h⟩
    unfold Tree.meetRecord at h
    split at h <;> rcases l with _|_|l <;> cases h
  · rintro ⟨_,_,h⟩
    unfold Tree.meetRecord at h
    split at h <;> cases h
  · intro none good
    apply False.elim
    apply none (u.own 2) (u.own 3)
    rw [(Tree.meetRecord_ok good).2.2.2]
    exact ⟨rfl,rfl⟩

theorem other {x : Bar} (hx : x ≠ .all) (more : Checks t.1 n s q) :
    Checks t.1 n s (Tree.bar t pc x q) := by
  refine idle (fun h => (h rfl).elim) ?_ (fun _ _ => more)
  rintro j u v _ rfl
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨l,h⟩
    unfold Tree.meetRecord at h
    split at h <;> rcases l with _|_|l <;> cases h
  · rintro ⟨_,_,h⟩
    unfold Tree.meetRecord at h
    split at h <;> cases h
  · intro _ _ h
    have e := h.1
    unfold Tree.meetRecord at e
    split at e
    · cases x <;> first | exact (hx rfl).elim | cases e
    · cases e

end Lachesis.SparseAttention.Grant.Checks
#print axioms Lachesis.SparseAttention.Grant.Checks.bar
