import Kernels.SparseAttention.HangItinerary

/-! # A pending rendezvous includes its own arrival

The first stage of a transfer is its issue. This shifts both the
offer and the wait by one. An unsuccessful shuffle may emit a
failure after the wait, which does not change its earlier stages. -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n pc arg : Nat} {ps : List Point} {b : Bar} {q : Tree} {u : Told}
  {next : Told → Pick → Tree} {ok : Offers → Bool} {ord : Bool}
  {tail : Told → Pick → List (List (Ev Loc))} {check : Told → Pick → Prop}

theorem visible_meet {ok : Bool} {tail : List (List (Ev Loc))}
    (h : Visible (Tree.meetRecord t m pc arg ord ok tail true u)) :
    Tree.meetRecord t m pc arg ord ok tail true u = ⟨Tree.met t m pc arg ord u ++ tail,[]⟩ := by
  unfold Tree.meetRecord at *
  split at h
  · rename_i eq
    rw [ite_eq_left eq]
    rfl
  · exact (h.no (by simp [Dry]) rfl).elim

private theorem regular {tail : List (List (Ev Loc))}
    (small : tail.length ≤ 1)
    (dry : ∀ st ∈ tail, ∀ a, Ev.acc a ∈ st → a.op.blocks = false) :
    Ordinary t m ⟨Tree.met t m pc arg ord u ++ tail,[]⟩ := by
  refine ⟨by simp [Tree.met]; omega,0,by decide,_,_,rfl,?_⟩
  rintro (_|_|p) j a ⟨hit,blocks⟩
  · rcases j with _|_|j <;> simp [Tree.met] at hit
    subst a; cases blocks
  · rcases j with _|j <;> simp [Tree.met] at hit
    subst a; exact ⟨by decide,_,_,rfl⟩
  · obtain ⟨st,hs,h⟩ := Option.bind_eq_some_iff.mp hit
    have hs : tail[p]? = some st := hs
    rw [dry st (List.mem_of_getElem? hs) a (List.mem_of_getElem? h)] at blocks
    contradiction

namespace Course

theorem meet (small : ∀ u v, (tail u v).length ≤ 1)
    (dry : ∀ u v st, st ∈ tail u v → ∀ a, Ev.acc a ∈ st → a.op.blocks = false)
    (more : ∀ (i : Nat) (x : Tree.Item), (H.runs t)[i]? = some x.recd →
      x.AtNode m (Tree.meeting t pc arg ord ok tail (fun _ _ => true) check) x.recd →
      Course H t (m+1) ps (next x.told x.pick)) :
    Course H t m (call n :: ps)
      (.ask (Tree.meeting t pc arg ord ok tail (fun _ _ => true) check) next) := by
  refine .step (some (call n)) ⟨rfl,rfl,?_⟩ (fun i x h ha _ => more i x h ha)
  rintro u v _ rfl h
  rw [visible_meet h]
  exact regular (small u v) (dry u v)

theorem fixedMeet (small : ∀ u v, (tail u v).length ≤ 1)
    (dry : ∀ u v st, st ∈ tail u v → ∀ a, Ev.acc a ∈ st → a.op.blocks = false)
    (more : Course H t (m+1) ps q) :
    Course H t m (call n :: ps)
      (.ask (Tree.meeting t pc arg ord ok tail (fun _ _ => true) check) fun _ _ => q) :=
  meet small dry (fun _ _ _ _ => more)

theorem bar (more : Course H t (m+1) ps q) :
    Course H t m (Progress.bar n b :: ps) (Tree.bar t pc b q) := by
  refine .step (some (Progress.bar n b)) ⟨rfl,rfl,?_⟩ (fun _ _ _ _ _ => more)
  rintro u v _ rfl h
  exact ⟨pc,u,visible_meet h⟩

theorem vote {v : Bool} {f : Bool → Tree}
    (more : Course H t (m+1) ps (f (H.ballot t.1 (wp t) m))) :
    Course H t m (call n :: ps) (Tree.vote t pc v f) := by
  refine meet (by intros; exact Nat.zero_le _) (by simp) ?_
  intro i x hr hx
  obtain ⟨_,_,sent⟩ := H.sent hr (History.meeting_offer x hx)
  rw [History.ballot_of sent] at more
  exact more

theorem reserve (more : Course H t (m+1) ps q) :
    Course H t m (⟨n,.reserve⟩ :: ps) (Tree.alloc t 118 q) := by
  refine .step (some ⟨n,.reserve⟩) ⟨rfl,rfl,?_⟩ (fun _ _ _ _ _ => more)
  rintro u v _ ⟨rfl,_⟩ h
  exact ⟨u,v,visible_meet h⟩

theorem shuffle {l : Fin 32} {y : Nat} (more : Course H t (m+1) ps q) :
    Course H t m (call n :: ps) (Tree.shuffle t pc arg l y q) := by
  refine .step (some (call n)) ⟨rfl,rfl,?_⟩ (fun _ _ _ _ _ => more)
  rintro u v _ rfl h
  unfold Tree.meetRecord at *
  split
  · split
    · exact regular (by simp) (by simp)
    · exact regular (tail := [[.fail]]) (by decide) (by simp)
  · split at h
    · contradiction
    · exact (h.no (by simp [Dry]) rfl).elim

theorem transfer {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
    (more : ∀ u v, Course H t (m+1) ps (next u v)) :
    Course H t m (call n :: ps) (.ask (Tree.transfer t pc arg op accesses check) next) := by
  refine .step (some (call n)) ⟨rfl,rfl,?_⟩ (fun _ x _ _ _ => more _ _)
  rintro u v _ rfl h
  unfold Tree.meetRecord at *
  split
  · refine ⟨le_rfl,1,le_rfl,_,_,rfl,?_⟩
    rintro (_|_|_|p) j a ⟨hit,blocks⟩
    all_goals rcases j with _|_|j <;> simp [Tree.met] at hit
    · subst a; cases blocks
    · subst a; exact ⟨by decide,_,_,rfl⟩
  · split at h
    · contradiction
    · exact (h.no (by simp [Dry]) rfl).elim

end Course
end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Course.transfer
