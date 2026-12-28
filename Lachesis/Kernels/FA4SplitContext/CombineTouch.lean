import Kernels.FA4SplitContext.CombineRoutine

/-! # Ordinary operations, with their actual decoded operands -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i m j n pc : Nat}
  {x : Entry Location} {r : Record} {y : Ev Location}

inductive Touch (t : S.Thread) (c : Call) (p : Launched) : Ev Location → Prop where
  | empty {y : Ev Location} (h : y.fp = []) (non : ∀ a, y ≠ .acc a) (ok : y ≠ .fail) :
      Touch t c p y
  | arg (i o k v) (decl : combine.program.params[i]? = some (argVar combine.program i)) :
      Touch t c p (.acc ⟨paramBytes (S:=S) t.1 (argVar combine.program i) o k,.read .weak .ret (.num v)⟩)
  | input (x : Buffer) (j v : Nat) (live : x = .cuQ ∧ j ≤ c.batch ∨ x = .counts ∧ j < c.batch) :
      Touch t c p (.acc ⟨source c p.ℓ x (4*j) 4,.read .weak .ret (.num v)⟩)
  | localW (off v) : Touch t c p (.acc ⟨localBytes t off 4,.write .weak v⟩)
  | localR (off n v) : Touch t c p (.acc ⟨localBytes t off n,.read .weak .ret (.num v)⟩)
  | warp {y : Ev Location} (m : Nat) (fp : y.fp = [(S.prog.env t).meet full m]) : Touch t c p y
  | bar {y : Ev Location} (fp : y.fp = [(S.prog.env t).bar 0]) : Touch t c p y

theorem Touch.clean (h : Touch t c p y) : y ≠ .fail := by
  rintro rfl
  cases h with
  | empty _ _ ok => exact ok rfl
  | warp _ fp | bar fp => cases fp

theorem offered_done {v values}
    (shape : (offered (S.prog.env t) pc v values).shape m r)
    (reply : (offered (S.prog.env t) pc v values).reply r) :
    ∃ s : State, ∃ u : Told, s.pc = pc ∧ s.meets = m ∧
      r = ⟨syncEvs (S.prog.env t) s full v false u,[]⟩ := by
  obtain ⟨s,u,hs,hm,h⟩ := shape
  refine ⟨s,u,hs,hm,?_⟩
  rcases h with h|⟨rfl,j,hj⟩|⟨rfl,conflict⟩
  · exact h
  · have got := reply _ _ u.ins rfl j
    rw [hj] at got
    contradiction
  have got := reply _ _ u.ins rfl
  have ok : Compatible pc values u.ins := fun j _ hj => Option.some.inj (hj.symm.trans (got j))
  exact ((by decide : true ≠ false) ((ok.site hs).symm.trans conflict)).elim

private theorem offered_touch {v values}
    (shape : (offered (S.prog.env t) pc v values).shape m r)
    (reply : (offered (S.prog.env t) pc v values).reply r) (mem : y ∈ r.own.flatten) :
    Touch t c p y := by
  obtain ⟨s,u,_,_,rfl⟩ := offered_done shape reply
  simp [syncEvs,meetEv] at mem
  rcases mem with rfl|rfl|rfl
  · exact .warp _ rfl
  · exact .warp _ rfl
  exact .warp _ rfl

set_option maxHeartbeats 1200000 in
theorem Routine.touch (h : Routine t c p a x)
    (shape : x.shape m r) (reply : x.reply r) (mem : y ∈ r.own.flatten) :
    Touch t c p y := by
  cases h with
  | start | grid | finish | close | wait =>
    cases shape
    simp at mem
    subst y
    exact .empty rfl (by intro a h; cases h) (by simp)
  | param decl =>
    cases reply
    simp at mem
    subst y
    exact .arg _ _ _ _ decl
  | pair decl =>
    cases reply
    simp at mem
    rcases mem with rfl|rfl <;> exact .arg _ _ _ _ decl
  | query le =>
    cases reply
    simp at mem
    subst y
    exact .input _ _ _ (.inl ⟨rfl,le⟩)
  | count hb =>
    cases reply
    simp at mem
    subst y
    exact .input _ _ _ (.inr ⟨rfl,hb⟩)
  | shfl => exact offered_touch shape reply mem
  | varied =>
    obtain ⟨_,_,s⟩ := shape
    exact offered_touch s reply mem
  | sync =>
    obtain ⟨s,u,_,_,rfl⟩ := barrier_done shape reply
    simp [syncEvs,meetEv,barEvs] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;>
      first | exact .empty rfl (by intro a h; cases h) (by simp) | exact .warp _ rfl | exact .bar rfl
  | fetch =>
    obtain ⟨_,rfl⟩ := shape
    simp [copiedBytes] at mem
    subst y
    exact .empty rfl (by intro a h; cases h) (by simp)
  | single =>
    cases reply
    simp at mem
    subst y
    exact .localR _ _ _
  | double =>
    cases reply
    simp at mem
    rcases mem with rfl|rfl <;> exact .localR _ _ _
  | scalar =>
    cases shape
    simp at mem
    subst y
    exact .localW _ _
  | result =>
    obtain ⟨_,_,rfl⟩ := shape
    simp at mem
    subst y
    exact .localW _ _

end Lachesis.FA4SplitContext.Combine
