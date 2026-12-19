import Proofs.Exist.Projection

/-!
# Write invariants of the selected events

The layout guarantees one width per read and no repeated byte of a
write. Check each access against a valid record of its thread.
-/

namespace Lachesis.Exist

open Lachesis.Real
open Realizable (run_valid)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

section

variable {T E V : Type} [DecidableEq T] {G : Exec (ids T Cta Clu L) E}
  {e : E} {p : Perf} {a : Access L V p} {read : V → Val}

theorem Matches.proper (h : Matches G e (effect read a)) (ha : a.op.writes → a.fp.Nodup)
    (hw : G.Writes e) : (G.fp e).Nodup := by
  by_cases hy : a.op.writes
  · rw [h.fp]
    exact ha hy
  · have eq := (h.write _).mpr ⟨hw,rfl⟩
    simp [effect,hy] at eq

theorem Matches.width (h : Matches G e (effect read a))
    (ha : a.op.reads → ∃ k, ∀ l ∈ a.fp, (G.space l).bits = k)
    (hr : G.Reads e) : ∃ k, ∀ l ∈ G.fp e, (G.space l).bits = k := by
  rw [h.fp]
  apply ha
  have hr' := (h.read _).mpr ⟨hr,rfl⟩
  obtain ⟨_,op⟩ := a
  cases op <;> simp [effect,Op.reads,Op.rv?] at hr' ⊢

end

omit [DecidableEq L] in
/-- A record of a run is a step from a state the run reaches. -/
private theorem reached {env : Env R L} {r : StepOut L} :
    ∀ {s₀ s : TState R} {rs : List (StepOut L)}, Run env s₀ rs s → r ∈ rs →
      ∃ ps x y, Run env s₀ ps x ∧ Valid env x r y := by
  intro s₀ s rs
  induction rs generalizing s₀ with
  | nil => intro _ h; cases h
  | cons r' rs ih =>
    intro hr hm
    obtain ⟨s',hv,hr⟩ := hr
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨[],s₀,s',rfl,hv⟩
    · obtain ⟨ps,x,y,hp,hx⟩ := ih hr hm
      exact ⟨r' :: ps,x,y,⟨s',hv,hp⟩,hx⟩

namespace Prefix

variable (p : Prefix P)

theorem proper {e : Node p.rs} (hw : p.full.Writes e) : (p.full.fp e).Nodup := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init l =>
    exact List.nodup_singleton _
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨a,rfl⟩ := p.own_access (e := ⟨_,hg⟩) rfl hx (.inr hw)
    have hm := p.thread_matches (e := ⟨_,hg⟩) rfl hx
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hr,row,hrow,hj⟩ := hx
    obtain ⟨_,_,hv⟩ := run_valid (p.run t) (List.mem_of_getElem? hr)
    have hmem : Ev.acc a ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hrow,List.mem_of_getElem? hj⟩
    exact hm.proper ((p.fit.nodup _ _ _ _ hv).1 _ hmem) hw
  | unit t i u j =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hg
    simp only [unitAt,Option.bind_eq_some_iff] at ha
    obtain ⟨r,hr,bs,hbs,hj⟩ := ha
    have hm := p.unit_matches (e := ⟨_,hg⟩) rfl hr hbs hj
    obtain ⟨_,_,_,hrun,hv⟩ := reached (p.run t) (List.mem_of_getElem? hr)
    exact hm.proper ((p.fit.nodup _ _ _ _ hv).2 (p.fit.maps.2 _ _ _ _ _ hrun hv) _
      (List.mem_flatten.mpr ⟨bs,List.mem_of_getElem? hbs,List.mem_of_getElem? hj⟩)) hw

theorem width {e : Node p.rs} (hr : p.full.Reads e) :
    ∃ k, ∀ l ∈ p.full.fp e, (p.full.space l).bits = k := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init l =>
    cases hr
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨a,rfl⟩ := p.own_access (e := ⟨_,hg⟩) rfl hx (.inl hr)
    have hm := p.thread_matches (e := ⟨_,hg⟩) rfl hx
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hrun,row,hrow,hj⟩ := hx
    obtain ⟨_,_,hv⟩ := run_valid (p.run t) (List.mem_of_getElem? hrun)
    have hmem : Ev.acc a ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hrow,List.mem_of_getElem? hj⟩
    exact hm.width ((p.fit.widths _ _ _ _ hv).1 _ hmem) hr
  | unit t i u j =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hg
    simp only [unitAt,Option.bind_eq_some_iff] at ha
    obtain ⟨r,hrun,bs,hbs,hj⟩ := ha
    have hm := p.unit_matches (e := ⟨_,hg⟩) rfl hrun hbs hj
    obtain ⟨_,_,_,hreach,hv⟩ := reached (p.run t) (List.mem_of_getElem? hrun)
    exact hm.width ((p.fit.widths _ _ _ _ hv).2 (p.fit.maps.2 _ _ _ _ _ hreach hv) _
      (List.mem_flatten.mpr ⟨bs,List.mem_of_getElem? hbs,List.mem_of_getElem? hj⟩)) hr

theorem layout {E : Type} {G : Exec (ids Th Cta Clu L) E} {ι : E → Node p.rs}
    (space : G.space = P.space) (same : ∀ e, Same G p.full e (ι e)) : Layout G where
  widths r h := by
    rw [space,← (same r).fp]
    exact p.width ((same r).reads.mpr h)
  writers w h := by
    rw [← (same w).fp]
    exact p.proper ((same w).writes.mpr h)

end Prefix

end Lachesis.Exist
