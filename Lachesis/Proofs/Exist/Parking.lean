import Proofs.Exist.Blocked
import Proofs.Exist.LaneCore

/-!
# The words a stalled batch needs to keep

A stalled batch keeps its local words, including its own warp and
CTA arrivals. It may have to take units on both CTAs of a grant
before it encounters a full hand-over byte. A later batch therefore
sees the same round and hand-over words, but possibly less room.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

structure Parked (a : Cut P) (offers : Th → Option Offer)
    (S : Set Th) (zone : Set L) : Prop where
  reserved : ∀ l ∈ zone, ¬Mutable P l ∧ ¬Stable P l
  run : ∀ M : Mem L, Retains P zone a.memory M →
    ∃ xs : Timeline Th L,
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan P.space M (Timeline.events xs) ∧ Consumes P M N ∧ (∀ l ∉ zone, ¬Mutable P l → N l = M l) ∧
      (∀ t ∈ S, ∃ r z, Posted a offers t r z ∧ Timeline.column xs t <+: stages r ∧
        ∀ Z : Mem L, Retains P zone N Z → Stalled P.space Z r (Timeline.column xs t).length) ∧
      (∀ t ∉ S, Timeline.column xs t = [])

namespace Parked

/-! ## A single stop for disjoint stalled groups

Run one group after the other. Each sees the original values of its
reserved words, and the second group preserves the words needed by the
first. The same final memory therefore witnesses all stalled reads. -/

variable {a : Cut P} {offers : Th → Option Offer}
  {S T : Set Th} {zone Q : Set L}

private theorem preserved {M N : Mem L} (x : Parked a offers S zone) (y : Parked a offers T Q)
    (rq : Disjoint zone Q) (less : Consumes P M N)
    (same : ∀ l ∉ zone, ¬Mutable P l → N l = M l) : Retains P Q M N := by
  refine ⟨?_,less⟩
  rintro l (hl|hl)
  · exact same l (fun hr => Set.disjoint_left.mp rq hr hl) (y.reserved l hl).1
  · exact same l (fun hr => (x.reserved l hr).2 hl) (a.fit.separate hl)

theorem union (x : Parked a offers S zone) (y : Parked a offers T Q)
    (st : Disjoint S T) (rq : Disjoint zone Q) : Parked a offers (S ∪ T) (zone ∪ Q) := by
  constructor
  · intro l h
    exact h.elim (x.reserved l) (y.reserved l)
  intro M keep
  obtain ⟨xs,scanX,lessX,fixX,onX,offX⟩ := x.run M
    (keep.mono (by intro _ h; exact Or.inl h))
  obtain ⟨ys,scanY,lessY,fixY,onY,offY⟩ := y.run _
    ((keep.mono (by intro _ h; exact Or.inr h)).trans (preserved x y rq lessX fixX))
  refine ⟨xs ++ ys,?_⟩
  rw [Timeline.events_append,List.foldl_append]
  refine ⟨scanX.append scanY,lessX.trans lessY,?_,?_,?_⟩
  · intro l hl hc
    exact (fixY l (fun h => hl (.inr h)) hc).trans (fixX l (fun h => hl (.inl h)) hc)
  · intro t ht
    rw [Timeline.column_append]
    rcases ht with ht|ht
    · rw [offY t (Set.disjoint_left.mp st ht),List.append_nil]
      obtain ⟨r,z,post,frames,block⟩ := onX t ht
      refine ⟨r,z,post,frames,fun Z hl => block Z ?_⟩
      exact (preserved y x rq.symm lessY fixY).trans (hl.mono (by intro _ h; exact Or.inl h))
    · rw [offX t (Set.disjoint_left.mp st.symm ht),List.nil_append]
      obtain ⟨r,z,post,frames,block⟩ := onY t ht
      exact ⟨r,z,post,frames,fun Z hl => block Z (hl.mono (by intro _ h; exact Or.inr h))⟩
  · intro t ht
    rw [Timeline.column_append,offX t (fun h => ht (.inl h)),offY t (fun h => ht (.inr h))]
    rfl

theorem collect {B : Type} (bs : Finset B) (crew : B → Set Th) (zone : B → Set L)
    (run : ∀ b ∈ bs, Parked a offers (crew b) (zone b))
    (disjoint : ∀ b ∈ bs, ∀ c ∈ bs, b ≠ c → Disjoint (crew b) (crew c) ∧ Disjoint (zone b) (zone c)) :
    Parked a offers {t | ∃ b ∈ bs, t ∈ crew b} {l | ∃ b ∈ bs, l ∈ zone b} := by
  classical
  induction bs using Finset.induction_on with
  | empty =>
    constructor
    · simp
    intro M _
    exact ⟨[],trivial,Consumes.same (fun _ _ => rfl),fun _ _ _ => rfl,by simp,fun _ _ => rfl⟩
  | @insert b bs hb ih =>
    have hx := run b (Finset.mem_insert_self _ _)
    have hy := ih (fun c hc => run c (Finset.mem_insert_of_mem hc))
      (fun c hc f hf => disjoint c (Finset.mem_insert_of_mem hc) f (Finset.mem_insert_of_mem hf))
    have hd (c) (hc : c ∈ bs) := disjoint b (Finset.mem_insert_self _ _) c
      (Finset.mem_insert_of_mem hc) (by rintro rfl; exact hb hc)
    have hs : {t | ∃ c ∈ insert b bs, t ∈ crew c} = crew b ∪ {t | ∃ c ∈ bs, t ∈ crew c} := by
      ext t; simp
    have hr : {l | ∃ c ∈ insert b bs, l ∈ zone c} = zone b ∪ {l | ∃ c ∈ bs, l ∈ zone c} := by
      ext l; simp
    rw [hs,hr]
    apply union hx hy
    · apply Set.disjoint_left.mpr
      rintro t ht ⟨c,hc,ht'⟩
      exact Set.disjoint_left.mp (hd c hc).1 ht ht'
    · apply Set.disjoint_left.mpr
      rintro l hl ⟨c,hc,hl'⟩
      exact Set.disjoint_left.mp (hd c hc).2 hl hl'

/-- Assemble a joint stop from an ordered schedule of the pending
stages. Each wait is judged in the memory at the end of the schedule. -/
theorem stuck {xs : Timeline Th L} (nonempty : S.Nonempty)
    (out : ∀ t ∉ S, Exited (P.env t) (a.s t))
    (off : ∀ t ∉ S, offers t = none)
    (scan : Scan P.space a.memory (Timeline.events xs))
    (on_ : ∀ t ∈ S, ∃ r z, Posted a offers t r z ∧ Timeline.column xs t <+: stages r ∧
      Stalled P.space ((Timeline.events xs).foldl Effect.advance a.memory) r (Timeline.column xs t).length)
    (quiet : ∀ t ∉ S, Timeline.column xs t = []) : Stuck a := by
  classical
  have whole (t : Th) : ∃ r z, t ∈ S →
      Posted a offers t r z ∧ Timeline.column xs t <+: stages r ∧
      Stalled P.space ((Timeline.events xs).foldl Effect.advance a.memory) r (Timeline.column xs t).length := by
    by_cases ht : t ∈ S
    · obtain ⟨r,z,post,frames,block⟩ := on_ t ht
      exact ⟨r,z,fun _ => ⟨post,frames,block⟩⟩
    · exact ⟨⟨[],[]⟩,a.s t,fun h => (ht h).elim⟩
  choose recOf dest ready using whole
  let w : Wave a := {
    group := S.toFinset, offers, recOf, dest, xs
    on := fun t h => (ready t (Set.mem_toFinset.mp h)).1
    off := fun t h => off t (mt Set.mem_toFinset.mpr h)
    frames := fun t h => (ready t (Set.mem_toFinset.mp h)).2.1
    quiet := fun t h => quiet t (mt Set.mem_toFinset.mpr h) }
  refine ⟨w,scan,?_,?_,?_⟩
  · obtain ⟨t,ht⟩ := nonempty
    exact ⟨t,Set.mem_toFinset.mpr ht⟩
  · exact fun t h => (ready t (Set.mem_toFinset.mp h)).2.2
  · exact fun t h => out t (mt Set.mem_toFinset.mpr h)

end Parked

end Lachesis.Exist
