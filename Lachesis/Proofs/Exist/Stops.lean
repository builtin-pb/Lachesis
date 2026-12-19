import Proofs.Exist.Base

/-!
# Admitting the performed stages and exhibiting a hang

A stopped thread supplies the one failed condition at the first unperformed
stage. These steps and the closed issued work suffice for D-FAIR.
-/

namespace Lachesis.Exist

open Exec List
open Realizable (Answers byRank closed)
open Lachesis.Real

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

namespace Prefix

variable (p : Prefix P) (stop : Th → Nat × Nat)

/-- Keep strictly earlier stages of each thread and exactly the work
they issue. Each stop names the first blocked stage or the end. -/
def done (e : Node p.rs) : Prop :=
  match e.1 with
  | .init _ => True
  | .own t i k _ => i < (stop t).1 ∨ (i = (stop t).1 ∧ k < (stop t).2)
  | .unit t i _ _ => i < (stop t).1 ∨ (i = (stop t).1 ∧ 0 < (stop t).2)

noncomputable def part :=
  Real.On P p.rs (Subtype.val : {e // p.done stop e} → _) (p.rank ∘ Subtype.val)

theorem unit_done {u i : Node p.rs} (hu : p.full.issueOf u = some i) :
    p.done stop u ↔ p.done stop i := by
  obtain ⟨b,hb⟩ := Exec.unitOf_some hu
  obtain ⟨t,n,a,j,h,_,rfl,_,hi,_⟩ := Real.unit_node (fun t => closed (p.run t)) hb
  simp only [done,hi]

theorem po_done {a b : Node p.rs} (ha : p.full.po a b) (hb : p.done stop b) : p.done stop a := by
  obtain ⟨t,i,k,_,i',k',_,h,h',_⟩ := po_pos ha
  simp only [done,h,h'] at hb ⊢
  omega

theorem before {a b : Node p.rs} (ha : p.full.Enables a b) (hb : p.done stop b) : p.done stop a := by
  rcases ha with ⟨_,h,_⟩ | h | ⟨⟨_,⟨⟨i,h,h'⟩,_⟩ | ⟨j,c,⟨hj,_⟩,hr⟩⟩,_⟩
  · exact p.po_done stop h hb
  · exact (p.unit_done stop h).mp hb
  · exact (p.unit_done stop h).mpr ((p.unit_done stop h').mp hb)
  · apply (p.unit_done stop hj).mpr
    unfold TrackedByArm at hr
    split at hr <;> try contradiction
    · exact p.po_done stop (hr.2.po rfl) hb
    · exact p.po_done stop (hr.2.1.po rfl) hb
    all_goals try exact p.po_done stop hr.1 hb
    rename_i i op he
    have hi : p.full.issueOf b = some i := by simp [Exec.issueOf,he]
    exact p.po_done stop hr.1 ((p.unit_done stop hi).mp hb)

theorem performs : p.full.RestrictsTo (p.done stop) (p.part stop) := by
  apply Real.performs
  intro e i b hd he
  have hi : p.full.issueOf e = some i := by simp [full,Exec.issueOf,he]
  refine ⟨(p.unit_done stop hi).mp hd, ?_⟩
  rintro fp s rfl
  obtain ⟨t,n,u,j,h,⟨fp',o⟩,rfl,_,_,ho⟩ := Real.unit_node (fun t => closed (p.run t)) he
  cases o <;> simp only [Op.mapR,Access.mk.injEq,reduceCtorEq,and_false] at ho
  obtain ⟨_,ho⟩ := ho
  have hs := Op.copy.inj ho
  simp only [done,hs] at hd ⊢
  exact hd

theorem admit_part (ok : Answers (p.part stop)) :
    (byRank (p.part stop) (p.rank ∘ Subtype.val)).Admitted :=
  let seq := p.serial_on Subtype.val Subtype.val_injective (p.performs stop).1 ok
  (seq.ranked fun _ l _ _ _ => On.init_write (P := P) (runs := p.rs)
    (ι := (Subtype.val : {e // p.done stop e} → _)) (σ := p.rank ∘ Subtype.val)
    (fun m => ⟨⟨⟨.init m,trivial⟩,trivial⟩,rfl⟩) l).admitted

/-- Every member of a grant is on the same side of the cut. -/
def Together : Prop :=
  ∀ a e, p.done stop e → (p.full.grant? e).isSome → (p.full.grant? a).map Prod.fst = (p.full.grant? e).map Prod.fst → p.done stop a

def fails (b : Node p.rs) : Prop :=
  p.full.Blocked (p.done stop) (byRank (p.part stop) (p.rank ∘ Subtype.val)) b

theorem hang (ok : Answers (p.part stop)) (together : p.Together stop)
    (later : ∀ e, p.full.IsThread e → ¬p.done stop e →
      ∃ b, p.full.WaitsAt (p.done stop) b ∧ (b = e ∨ p.full.po b e))
    (stopped : ∃ e, p.full.IsThread e ∧ ¬p.done stop e)
    (blocked : ∀ b, p.full.WaitsAt (p.done stop) b → p.fails stop b) :
    p.full.HangAt (p.done stop) := by
  refine ⟨?_,fun _ _ hd hw => p.before stop hw hd,fun _ _ hd hu => (p.unit_done stop hu).mpr hd,
    later,stopped,together,byRank (p.part stop) (p.rank ∘ Subtype.val),
    p.performs stop,p.admit_part stop ok,blocked⟩
  intro e he
  obtain ⟨l,he⟩ := Real.On.isInit he
  change e = _ at he
  subst e
  trivial

/-- At the first unperformed stage, exactly one thread event, a
condition that fails on the final values. -/
structure Blocked (t : Th) : Prop where
  wait : ∃ b : Node p.rs, b.1 = .own t (stop t).1 (stop t).2 0 ∧
    p.full.blocks b ∧ p.fails stop b
  alone : ∀ j, Good p.rs (.own t (stop t).1 (stop t).2 j) → j = 0

theorem first {t : Th} {b : Node p.rs} (hn : b.1 = .own t (stop t).1 (stop t).2 0)
    (hw : p.full.blocks b) : p.full.WaitsAt (p.done stop) b ∧ p.full.thOf b = some t := by
  have hg : Good p.rs (.own t (stop t).1 (stop t).2 0) := hn ▸ b.2
  have hb : b = ⟨_,hg⟩ := Subtype.ext hn
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
  have he : p.full.ev b = .own t (t,(stop t).1) (stop t).2 x := hb ▸ Real.ev_own hg hx
  refine ⟨⟨by simp [done,hn],hw,?_⟩,by simp [Exec.thOf,he]⟩
  intro e hpo
  obtain ⟨u,i,k,j,i',k',j',h1,h2,hlt⟩ := po_pos hpo
  rw [hn] at h2
  cases h2
  simp only [done,h1]
  exact hlt

/-- A local criterion on each thread suffices for a hang. No one needs
to prove facts on units, or on all WaitsAt, for each kind of wait. -/
theorem at_stops (ok : Answers (p.part stop)) (together : p.Together stop)
    (someWait : ∃ t, p.Blocked stop t)
    (each : ∀ t, p.Blocked stop t ∨
      ((stop t).1 = (p.rs t).length ∧ Exited (P.env t) (p.s t))) :
    p.full.HangAt (p.done stop) ∧
      ∀ t, (∀ e, p.full.thOf e = some t → p.done stop e) → Exited (P.env t) (p.s t) := by
  have later : ∀ e, p.full.IsThread e → ¬p.done stop e →
      ∃ b, p.full.WaitsAt (p.done stop) b ∧ (b = e ∨ p.full.po b e) ∧ p.fails stop b := by
    rintro ⟨n,hg⟩ ⟨u,r,k,y,he⟩ hn
    cases n with
    | init => cases he
    | unit t i j q =>
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
      rw [full,Real.ev_unit hg hx] at he
      cases he
    | own t i z j =>
      simp only [done] at hn
      rcases each t with h | ⟨ho,_⟩
      · obtain ⟨b,hb,hw,hf⟩ := h.wait
        refine ⟨b,(p.first stop hb hw).1,?_,hf⟩
        by_cases atStop : i = (stop t).1 ∧ z = (stop t).2
        · obtain ⟨rfl,rfl⟩ := atStop
          left
          apply Subtype.ext
          exact hb.trans (congrArg (Name.own t (stop t).1 (stop t).2) (h.alone j hg).symm)
        right
        obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
        have hbg : Good p.rs (.own t (stop t).1 (stop t).2 0) := hb ▸ b.2
        have hb' : b = ⟨_,hbg⟩ := Subtype.ext hb
        obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hbg
        refine ⟨t,_,_,_,_,_,_,hb' ▸ Real.ev_own hbg hw,Real.ev_own hg hx,?_⟩
        change (t = t ∧ (stop t).1 < i) ∨ ((t, (stop t).1) = (t,i) ∧ (stop t).2 < z)
        simp only [Prod.mk.injEq, true_and,eq_self]
        omega
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
        simp only [ownAt, Option.bind_eq_some_iff] at hx
        obtain ⟨r,hr,_⟩ := hx
        exact (hn (.inl (by rw [ho]; exact (List.getElem?_eq_some_iff.mp hr).1))).elim
  refine ⟨p.hang stop ok together (fun e he hn => ?_) ?_ ?_,?_⟩
  · obtain ⟨b,hb,h,_⟩ := later e he hn
    exact ⟨b,hb,h⟩
  · obtain ⟨t,h⟩ := someWait
    obtain ⟨b,hb,hw,_⟩ := h.wait
    have hh := (p.first stop hb hw).1
    exact ⟨b,hh.thread,hh.1⟩
  · intro e he
    obtain ⟨b,hb,rfl | h,hf⟩ := later e he.thread he.1
    · exact hf
    · exact (hb.1 (he.2.2 _ h)).elim
  · intro t all
    rcases each t with h | ⟨_,ho⟩
    · obtain ⟨b,hb,hw,_⟩ := h.wait
      have hh := p.first stop hb hw
      exact (hh.1.1 (all _ hh.2)).elim
    · exact ho

end Prefix

end Lachesis.Exist
