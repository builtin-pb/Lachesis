import Proofs.Snapshot.Fp8Gemm.Moves.Allocator

/-! # What a CTA's allocator holds after each change

The changes of one allocator form one history. Once the permit is given back no later change grants anything, so the
bound stays 0; and once the columns are freed after that they stay free. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Prog Grant Protocol

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {u : Nat} {x y z r : E}

/-- A write of the word after the launch. -/
def Edits (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) (e : E) : Prop :=
  G.Writes e ∧ ¬G.IsInit e ∧ G.In e (.alloc u)

/-- The three updates. -/
inductive Made : Upd → Prop
  | grant (b : Nat) : Made (.alloc b 16)
  | yield : Made .relinquish
  | free (a : Nat) : Made (.dealloc a 16)

include v in
theorem edit_facts (e : Edits G u x) : G.Reads x ∧ G.Writes x ∧ G.obj x ∧ G.fp x = [.alloc u] ∧
    ∃ o, Made o ∧ G.upd? x = some o := by
  cases change v e.1 e.2.1 e.2.2 with
  | grant _ _ _ _ _ _ _ ev => exact ⟨by rw [Exec.Reads,Exec.acc?,ev]; rfl,e.1,by rw [Exec.obj,Exec.acc?,ev]; rfl,
      by rw [Exec.fp,ev]; rfl,_,.grant _,by rw [Exec.upd?,Exec.acc?,ev]; rfl⟩
  | yield _ _ _ _ _ ev => exact ⟨by rw [Exec.Reads,Exec.acc?,ev]; rfl,e.1,by rw [Exec.obj,Exec.acc?,ev]; rfl,
      by rw [Exec.fp,ev]; rfl,_,.yield,by rw [Exec.upd?,Exec.acc?,ev]; rfl⟩
  | free _ _ _ _ _ _ ev => exact ⟨by rw [Exec.Reads,Exec.acc?,ev]; rfl,e.1,by rw [Exec.obj,Exec.acc?,ev]; rfl,
      by rw [Exec.fp,ev]; rfl,_,.free _,by rw [Exec.upd?,Exec.acc?,ev]; rfl⟩

include v in
/-- The launch's state of the word, from which the changes start. -/
theorem word_object (u : Nat) : ∃ z, Object G z (Edits G u) ∧ G.fp z = [.alloc u] ∧ G.wv z = .tmem TmemState.init := by
  obtain ⟨z,hz⟩ := v.index.part.initial (.alloc u)
  have fp : G.fp z = [.alloc u] := by rw [Exec.fp,hz]
  refine ⟨z,⟨⟨.alloc u,by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl⟩,by simp [Exec.Writes,hz],
    by simp [Exec.Reads,Exec.acc?,hz],?_,?_,fun _ _ _ => .inl ⟨_,_,hz⟩⟩,fp,by rw [Exec.wv,hz]; rfl⟩
  · rintro a wr ⟨l,atA,atZ⟩
    rw [Exec.In,fp,List.mem_singleton] at atZ
    subst l
    by_cases fresh : G.IsInit a
    · obtain ⟨l,v',ha⟩ := fresh
      obtain rfl : Loc.alloc u = l := by simpa [Exec.In,Exec.fp,ha] using atA
      exact .inr (.inl (v.index.part.events.init_unique ha hz))
    exact .inr (.inr ⟨wr,fresh,atA⟩)
  intro a ed l
  rw [Exec.In,Exec.In,fp,(edit_facts v ed).2.2.2.1]

include v in
theorem edits_finite (u : Nat) : Set.Finite {e | Edits G u e} :=
  v.index.part.events.finite_noninitial.subset fun _ e => e.2.1

variable {v}

/-- What an update leaves of the bound and of the grant at column 0. -/
theorem kept_cap {o : Upd} (made : Made o) (s : TmemState) (zero : s.cap = 0) :
    ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ s'.cap = 0 ∧ (s.holds 0 16 = false → s'.holds 0 16 = false) := by
  cases made with
  | grant b => exact ⟨s,by simp [Upd.eval,zero],zero,id⟩
  | yield => exact ⟨{s with cap := 0},by simp [Upd.eval],rfl,id⟩
  | free a =>
    by_cases held : s.holds a 16
    · refine ⟨{s with sizes := s.sizes.set (a/unitCols) 0},by simp [Upd.eval,held],zero,fun no => ?_⟩
      simp only [TmemState.holds,Nat.zero_div,Nat.zero_mod,beq_self_eq_true,Bool.true_and,beq_eq_false_iff_ne,ne_eq,
        List.getElem?_set] at no ⊢
      split <;> simp_all
    exact ⟨s,by simp [Upd.eval,held],zero,id⟩

theorem kept_tmem {o : Upd} (made : Made o) (s : TmemState) : ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' := by
  cases made with
  | grant b => simp only [Upd.eval]; split <;> exact ⟨_,rfl⟩
  | yield => exact ⟨_,rfl⟩
  | free a => simp only [Upd.eval]; split <;> exact ⟨_,rfl⟩

section
variable (O : Object G z (Edits G u)) (base : G.wv z = .tmem TmemState.init)
include v O base

omit base in
/-- A change writes its update of what the write before it left. -/
theorem from_source (ex : Edits G u x) : ∃ y l o, G.rf y l x ∧ (y = z ∨ Edits G u y) ∧ G.Before y x ∧ Made o ∧ G.upd? x = some o ∧
    ∀ s, G.wv y = .tmem s → G.wv x = (o.eval (.tmem s)).getD (.tmem s) := by
  obtain ⟨read,_,obj,_,o,made,upd⟩ := edit_facts v ex
  have act : ∀ {e}, Edits G u e → G.Reads e ∧ G.Writes e ∧ G.obj e := fun e => ⟨(edit_facts v e).1,e.1,(edit_facts v e).2.2.1⟩
  obtain ⟨y,l,rf,which⟩ := O.source v.admitted obj read (O.exactBytes _ ex)
  refine ⟨y,l,o,rf,which,.single (.inr (.inr ⟨l,rf⟩)),made,upd,fun s hs => ?_⟩
  have value := O.value v.admitted act obj (O.exactBytes _ ex) rf (by rw [hs]; rfl)
  rw [(update_facts upd (by cases made <;> rfl)).2.2.2,value,hs]

theorem holds_state (which : x = z ∨ Edits G u x) : ∃ s, G.wv x = .tmem s := by
  rcases which with rfl|ex
  · exact ⟨_,base⟩
  refine (time_wf v.admitted (edits_finite v u)).induction (P := fun x => ∃ s, G.wv x = .tmem s) ex ?_
  intro x ex ih
  obtain ⟨y,_,o,_,which,before,made,_,value⟩ := from_source (v := v) O ex
  obtain ⟨s,hs⟩ : ∃ s, G.wv y = .tmem s := by
    rcases which with rfl|ey
    · exact ⟨_,base⟩
    exact ih y ey before
  rw [value s hs]
  exact kept_tmem made s

omit base in
/-- What a change reads, when an earlier change is known. -/
theorem source_from (er : Edits G u r) (ex : Edits G u x) (ne : x ≠ r) (prior : G.Com r x ∨ G.po r x) :
    ∃ y o, Edits G u y ∧ (y = r ∨ G.co r y) ∧ G.Before y x ∧ Made o ∧ G.upd? x = some o ∧
      ∀ s, G.wv y = .tmem s → G.wv x = (o.eval (.tmem s)).getD (.tmem s) := by
  have act : ∀ {e}, Edits G u e → G.Reads e ∧ G.Writes e ∧ G.obj e := fun e => ⟨(edit_facts v e).1,e.1,(edit_facts v e).2.2.1⟩
  obtain ⟨y,l,o,rf,which,before,made,upd,value⟩ := from_source (v := v) O ex
  have le := O.bound v.admitted act (act ex).2.2 (O.exactBytes _ ex) rf er ne (prior.imp id .inl)
  refine ⟨y,o,?_,le.imp Eq.symm id,before,made,upd,value⟩
  rcases which with rfl|ey
  · rcases le with e|co
    · exact e ▸ er
    exact (v.admitted.wf.co_irrefl _ (v.admitted.wf.co_trans _ _ _ (O.first v.admitted act er) co
      (O.overlap (fun _ => Iff.rfl) (fun _ => Iff.rfl)))).elim
  exact ey

omit base in
/-- A property the updates keep holds from the change that brings it on. -/
theorem onward {P : TmemState → Prop} (er : Edits G u r) (first : ∃ s, G.wv r = .tmem s ∧ P s)
    (keep : ∀ o, Made o → ∀ s, P s → ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ P s')
    (ex : Edits G u x) (le : x = r ∨ G.co r x) : ∃ s, G.wv x = .tmem s ∧ P s := by
  revert le
  refine (time_wf v.admitted (edits_finite v u)).induction
    (P := fun x => x = r ∨ G.co r x → ∃ s, G.wv x = .tmem s ∧ P s) ex ?_
  intro x ex ih le
  rcases le with rfl|co
  · exact first
  obtain ⟨y,o,ey,le,before,made,_,value⟩ := source_from (v := v) O er ex (fun e => v.admitted.wf.co_irrefl _ (e ▸ co))
    (.inl (.inr (.inl co)))
  obtain ⟨s,hs,ps⟩ := ih y ey before le
  obtain ⟨s',eq,ps'⟩ := keep o made s ps
  exact ⟨s',by rw [value s hs,eq],ps'⟩
end

end Lachesis.Gemm.Moves
