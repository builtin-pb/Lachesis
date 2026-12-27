import Proofs.Exist.WaveEnd
import Proofs.Exist.Single

/-!
# Serving one independent instruction or returning poll

Data accesses leave the reserved words unchanged. The stage decomposition
of a whole record therefore gives a one-thread extension with the same
meeting clocks and all the old CTA credit.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} {P : Prog Th Cta Clu L R}

private theorem data_step [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R] {r : StepOut L}
    (fit : Basis P) (own : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, P.space l ≠ .res)
    (unit : ∀ b ∈ r.unit.flatten, b.op.writes → ∀ l ∈ b.fp, ¬Control P l)
    (x : Effect L) (h : x ∈ steps r) (hw : x.wv ≠ none) (l : L) (hl : l ∈ x.fp) :
    ¬Control P l := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨bs,hbs,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact unit _ (List.mem_flatten.mpr ⟨_,hbs,mem_byTier.mp hb⟩)
      (by simpa [effect] using hw) l hl
  · obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp h
    cases y <;> simp only [ownStep,reduceCtorEq,Option.some.injEq] at he
    subst x
    exact fun h => own _ hy _ hl (fit.control h).1

variable [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th] {a : Cut P}

theorem one (geo : Basis P) {t : Th} {r : StepOut L} {z : TState R}
    (valid : Valid (P.env t) (a.s t) r z)
    (serial : Serial P.space a.memory r) (meets : z.meets = (a.s t).meets)
    (clu : z.clu = (a.s t).clu) (noMeet : ∀ l o y, Ev.meet l o y ∉ r.own.flatten)
    (data : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, P.space l ≠ .res)
    (failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → P.answer n = some none)
    (called : Ev.launchDependents false ∉ r.own.flatten) :
    ∃ w : Wave a, w.group = {t} ∧ w.dest t = z ∧ Whole w.extended := by
  have posted : Posted a (fun _ => none) t r z :=
    ⟨valid,by simp,fun l o y => by simp [noMeet],failed,called⟩
  let w : Wave a := {
    group := {t}
    recOf := fun _ => r
    dest := fun _ => z
    offers := fun _ => none
    xs := Timeline.atThread t (stages r)
    on := fun u hu => by obtain rfl := Finset.mem_singleton.mp hu; exact posted
    off := fun _ _ => rfl
    frames := fun u hu => by
      obtain rfl := Finset.mem_singleton.mp hu
      rw [Timeline.column_at,ite_eq_left rfl]
    quiet := fun u hu => by
      rw [Timeline.column_at,ite_eq_right (Ne.symm (Finset.notMem_singleton.mp hu))] }
  have whole : w.Whole := by
    intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact (Timeline.column_at _ _ _).trans (ite_eq_left rfl)
  have eq : Timeline.events w.xs = steps r :=
    (Timeline.events_at t (stages r)).trans (stages_flatten ⟨valid.issueAlone,Realizable.sourced valid⟩)
  have scan : Scan P.space a.memory (Timeline.events w.xs) := eq.symm ▸ serial
  have unchanged (u : Th) : (w.state u).meets = (a.s u).meets ∧
      (w.state u).clu = (a.s u).clu := by
    by_cases hu : u = t
    · subst u
      simp only [Wave.state,w,Finset.mem_singleton,ite_true]
      exact ⟨meets,clu⟩
    · simp [Wave.state,w,hu]
  have cl : w.Clocks := by
    constructor
    · intro u v h
      rw [(unchanged u).2,(unchanged v).2]
      exact a.clocks _ _ h
    · exact fun u => (unchanged u).1.ge
    · intro u _ x hx c μ n hl
      exact (data x hx _ hl (geo.words.1 c μ n).1).elim
  have credit : w.extended.Intact → Cut.Credit P w.finalMem := by
    intro intact c b
    unfold Wave.finalMem
    have new : (w.rs t)[(a.rs t).length]? = some r := w.next (Finset.mem_singleton_self t)
    rw [eq,keeps (M := a.memory) (Q := Control P)
      (data_step geo data (intact _ _ _ new)) _ (.inr (.inl ⟨c,b,rfl⟩))]
    exact a.credit c b
  exact ⟨w,rfl,rfl,w.advance geo scan whole cl credit⟩

/-- A nonblocking step extends the cut, including tensor copies with
out-of-bounds fills and failed try_cancel operations. -/
theorem ordinary (geo : Basis P) (a : Cut P)
    {t : Th} {g : Guard R} {i : Instr R}
    (line : (P.env t).code[(a.s t).pc]? = some (g,i))
    (off : g.eval (P.env t) (a.s t) = some false ∨ independent i)
    {r s} (choice : Valid (P.env t) (a.s t) r s) :
    Grows a := by
  obtain ⟨n,hn⟩ : ∃ n, P.answer n = some none ∨ (P.env t).NoCancel := by
    rcases geo.fails with ⟨n,h⟩ | h
    · exact ⟨n,.inl h⟩
    · exact ⟨0,.inr (h t)⟩
  obtain ⟨u,z,hv,hs,ht,hc,hw,hf,hd⟩ := Single.replay P.space a.memory n (fun no k m x sem o d h => geo.reduces t no g k m x sem o d (List.mem_of_getElem? (h ▸ line))) line off choice
    ((a.next t).2 _ _ choice)
  have failed (k) (hk : Ev.issue (.tryCancel k) ∈ u.own.flatten) : P.answer k = some none := by
    rw [hf k hk]
    obtain ⟨row,mem,h⟩ := List.mem_flatten.mp hk
    exact hn.resolve_right fun no => hv.noCancel no row mem k h
  obtain ⟨w,hg,_,whole⟩ := one (a := a) (t := t) geo hv hs ht hc hw (geo.ordinary line off hv) failed hd
  exact ⟨w,⟨t,by rw [hg]; simp⟩,whole⟩

#print axioms ordinary

end Lachesis.Exist
