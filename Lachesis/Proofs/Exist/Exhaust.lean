import Proofs.Exist.Groups
import Proofs.Exist.Ordinary
import Proofs.Exist.Lane
import Proofs.Exist.PollBatch

/-!
# Exhausting active instructions

With no independent step, a live thread is at a poll or a meeting.
The polls depend only on bytes. They can return at the original cut
or keep their first attempts alongside all stalled rendezvous.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

private theorem Polled.posted {r : StepOut L} {z : TState R} {a : Cut P} {offers : Th → Option Offer} {t : Th}
    (h : Polled P (P.env t) (a.s t) r z) (off : offers t = none) :
    Posted a offers t r z := by
  refine ⟨h.valid,by simp [off],?_,?_,?_⟩
  · intro l o y
    simp only [off,reduceCtorEq,false_and,and_false,iff_false]
    intro hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  · intro n hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  · intro hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction

private theorem polled (geo : Basis P) {a : Cut P} {t : Th} {r : StepOut L} {z : TState R}
    (h : Polled P (P.env t) (a.s t) r z) (serial : Serial P.space a.memory r) : Grows a := by
  have single : ∃ w : Wave a, w.group = {t} ∧ w.dest t = z ∧ Whole w.extended := by
    refine one (t := t) geo h.valid serial h.meets h.clu ?_ ?_ ?_ ?_
    · intro l o y hx
      obtain ⟨_,e,_⟩ := h.own _ hx
      contradiction
    · intro x hx l hl
      obtain ⟨b,rfl,hb⟩ := h.own _ hx
      exact (hb _ hl).1
    · intro n hx
      obtain ⟨_,e,_⟩ := h.own _ hx
      contradiction
    · intro hx
      obtain ⟨_,e,_⟩ := h.own _ hx
      contradiction
  obtain ⟨w,hg,_,whole⟩ := single
  exact ⟨w,⟨t,by rw [hg]; simp⟩,whole⟩

/-- Issue the polls first. A grant we leave waiting for its hand-over
has done nothing past that wait, so no byte a poll reads has changed. -/
private theorem joint (geo : Basis P) {a : Cut P} (no : ¬Grows a)
    {offers : Th → Option Offer} {S T : Set Th} {zone : Set L}
    (meet : Parked a offers T zone) (words : ∀ l ∈ zone, ¬Byte P l)
    (poll : ∀ t ∈ S, PollAt (P.env t) (a.s t))
    (sep : Disjoint S T) (off : ∀ t ∉ T, offers t = none)
    (live : (S ∪ T).Nonempty)
    (out : ∀ t ∉ S ∪ T, Exited (P.env t) (a.s t)) : Stuck a := by
  classical
  let us := S.toFinset.toList
  have mem (t) : t ∈ us ↔ t ∈ S := by simp [us]
  have nd : us.Nodup := Finset.nodup_toList _
  rcases poll_batch geo (M := a.memory) a us nd (fun t h => poll t ((mem t).mp h)) with
    ⟨t,_,r,z,hp,hs⟩|⟨r,z,scan,same,all⟩
  · exact (no (polled geo hp hs)).elim
  let st (t) := (stages (r t)).take 1
  let xs := Timeline.each us st
  let N := (Timeline.events xs).foldl Effect.advance a.memory
  have eq : Timeline.events xs = us.flatMap (fun t => beforeStage (r t) 1) :=
    Timeline.events_each us st
  rw [← eq] at scan same all
  have ret : Retains P zone a.memory N := by
    refine ⟨?_,Consumes.same fun l ha => same l (fun h => h.1 (geo.alloc ha))⟩
    intro l hl
    exact same l (hl.elim (words l) (fun stable b => geo.byte b stable))
  obtain ⟨ys,scanY,_,fixY,onY,offY⟩ := meet.run N ret
  let Z := (Timeline.events ys).foldl Effect.advance N
  have post : Poll.Published P N Z := by
    intro l hb
    by_cases hc : Mutable P l
    · rcases hc with cell|alloc
      · exact (hb.2.1 cell).elim
      · exact (hb.1 (geo.alloc alloc)).elim
    · exact fixY l (fun h => words l h hb) hc
  have offX (t) (ht : t ∉ S) : Timeline.column xs t = [] := by
    unfold xs
    rw [Timeline.column_each _ _ nd t,ite_eq_right (mt (mem t).mp ht)]
  refine Parked.stuck (xs := xs ++ ys) (offers := offers) live out
    (fun t h => off t (fun ht => h (.inr ht))) ?_ ?_ ?_
  · rw [Timeline.events_append]
    exact scan.append scanY
  · intro t ht
    rw [Timeline.column_append,Timeline.events_append,List.foldl_append]
    rcases ht with ht|ht
    · have hu := (mem t).mpr ht
      have nt := Set.disjoint_left.mp sep ht
      rw [offY t nt,List.append_nil]
      obtain ⟨hp,hs⟩ := all t hu
      have hx : Timeline.column xs t = st t := by
        unfold xs
        rw [Timeline.column_each _ _ nd t,ite_eq_left hu]
      rw [hx]
      refine ⟨r t,z t,hp.posted (off t nt),List.take_prefix _ _,?_⟩
      have len : (st t).length = 1 := by
        have lt := (hs Z post).lt
        simp [st,List.length_take,Nat.min_eq_left lt.le]
      rw [len]
      exact hs Z post
    · rw [offX t (Set.disjoint_left.mp sep.symm ht),List.nil_append]
      obtain ⟨r,z,hp,hx,blocked⟩ := onY t ht
      exact ⟨r,z,hp,hx,blocked Z .refl⟩
  · intro t ht
    rw [Timeline.column_append,offY t (fun h => ht (.inr h)),List.append_nil]
    exact offX t (fun h => ht (.inl h))

theorem waiting (geo : Basis P) (a : Cut P) (no : ¬Grows a)
    (steps : ∀ t, ¬Exited (P.env t) (a.s t) →
      ∃ r s', Valid (P.env t) (a.s t) r s')
    (active : ∀ t g i, (P.env t).code[(a.s t).pc]? = some (g,i) →
      g.eval (P.env t) (a.s t) = some true ∧ independent i = false)
    (live : ∃ t, ¬Exited (P.env t) (a.s t)) :
    Faults a ∨ Stuck a := by
  classical
  let polls : Set Th := {t | PollAt (P.env t) (a.s t)}
  let crew := Finset.univ.filter fun t => ¬Exited (P.env t) (a.s t) ∧ t ∉ polls
  have mem (t) : t ∈ crew ↔ ¬Exited (P.env t) (a.s t) ∧ t ∉ polls := by simp [crew]
  have ready (t) : ∃ i x, t ∈ crew → Lane.Present a t i x ∧
      ∀ ins (M : Mem L), Lane.Prepared P (P.env t) (a.s t) i x ins M := by
    by_cases ht : t ∈ crew
    · obtain ⟨run,np⟩ := (mem t).mp ht
      obtain ⟨r,z,hv⟩ := steps t run
      cases line : (P.env t).code[(a.s t).pc]? with
      | none => exact (run line).elim
      | some p =>
        obtain ⟨g,i⟩ := p
        obtain ⟨on_,dep⟩ := active _ _ _ line
        have mask : i.mask ≠ none := fun m => np ⟨g,i,line,on_,m,dep,r,z,hv⟩
        obtain ⟨x,legal,prep⟩ := Lane.prepare (t := t) geo ⟨_,a.run t⟩ line on_ mask
          (fun c d e => (a.next t).1 g c d (e ▸ line)) hv
        exact ⟨i,x,fun _ => ⟨⟨⟨g,line,on_⟩,mask,Lane.valid_named line on_ mask hv,legal⟩,prep⟩⟩
    · exact ⟨.exit,0,fun h => (ht h).elim⟩
  choose i x hi using ready
  let F : Frontier a := ⟨crew,i,x,fun t h => (hi t h).1,fun t h => (hi t h).2⟩
  rcases F.meetings geo geo.counts with yes|⟨zone,hR,words⟩
  · exact .inl (yes.resolve_left no)
  have sep : Disjoint polls (↑F.crew : Set Th) :=
    Set.disjoint_left.mpr fun t hp hc => ((mem t).mp hc).2 hp
  have out (t) (ht : t ∉ polls ∪ (↑F.crew : Set Th)) : Exited (P.env t) (a.s t) := by
    by_contra live
    exact ht (.inr ((mem t).mpr ⟨live,fun h => ht (.inl h)⟩))
  right
  apply joint geo no hR words (fun _ h => h) sep (fun _ h => ite_eq_right h) _ out
  obtain ⟨t,ht⟩ := live
  exact ⟨t,by_contra fun hn => ht (out _ hn)⟩

end Lachesis.Exist
