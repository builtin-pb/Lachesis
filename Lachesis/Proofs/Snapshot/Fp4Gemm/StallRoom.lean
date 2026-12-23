import Proofs.Snapshot.Fp4Gemm.StallChange
import Proofs.Snapshot.Shared.Protocol.Word
import Proofs.Snapshot.Shared.Protocol.Debt

/-! # What a CTA's allocator holds after each change

The changes of one allocator form one history. Once the permit is given back no later change grants anything, so the bound
stays 0; and once the columns are freed after that they stay free. So a wait for either answers once the step it waits for is
done (`answered`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {u : Nat} {x y z r w : {e // C.D e}}

/-- A write of the word after the launch. -/
def Edits {E : Type} (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) (e : E) : Prop := G.Writes e ∧ ¬G.IsInit e ∧ G.In e (.alloc u)

/-- The three updates. -/
inductive Made' : Upd → Prop
  | grant (b : Nat) : Made' (.alloc b 16)
  | yield : Made' .relinquish
  | free (a : Nat) : Made' (.dealloc a 16)

section
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

theorem edit_facts (e : Edits C.H u x) : C.H.Reads x ∧ C.H.Writes x ∧ C.H.obj x ∧ C.H.fp x = [.alloc u] ∧ ∃ o, Made' o ∧ C.H.upd? x = some o := by
  cases H.change T (.inl ⟨u,rfl⟩) e.1 e.2.1 e.2.2
  all_goals
    rename_i ev
    refine ⟨by rw [Exec.Reads,Exec.acc?,ev]; rfl,e.1,by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl,?_⟩
    rw [Exec.upd?,Exec.acc?,ev]
    first | exact ⟨_,.grant _,rfl⟩ | exact ⟨_,.yield,rfl⟩ | exact ⟨_,.free _,rfl⟩

/-- The launch's state of the word, from which the changes start. -/
theorem word_object (u : Nat) : ∃ z, Object C.H z (Edits C.H u) ∧ C.H.fp z = [.alloc u] ∧ C.H.wv z = .tmem TmemState.init := by
  obtain ⟨z,hz⟩ := v.index.part.initial (.alloc u)
  have fp : C.H.fp z = [.alloc u] := by rw [Exec.fp,hz]
  refine ⟨z,⟨⟨.alloc u,by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl⟩,by simp [Exec.Writes,hz],
    by simp [Exec.Reads,Exec.acc?,hz],?_,?_,fun _ _ _ => .inl ⟨_,_,hz⟩⟩,fp,by rw [Exec.wv,hz]; rfl⟩
  · rintro a wr ⟨l,atA,atZ⟩
    rw [Exec.In,fp,List.mem_singleton] at atZ
    subst l
    by_cases fresh : C.H.IsInit a
    · obtain ⟨l,v',ha⟩ := fresh
      obtain rfl : Loc.alloc u = l := by simpa [Exec.In,Exec.fp,ha] using atA
      exact .inr (.inl (v.index.part.events.init_unique ha hz))
    exact .inr (.inr ⟨wr,fresh,atA⟩)
  intro a ed l
  rw [Exec.In,Exec.In,fp,(edit_facts H T ed).2.2.2.1]
end

theorem edits_finite (u : Nat) : Set.Finite {e | Edits C.H u e} :=
  (C.index.restrict C.total C.events C.stuck C.restricted).1.part.events.finite_noninitial.subset fun _ e => e.2.1

/-- What an update leaves of the bound and of the grant at column 0. -/
theorem kept_cap {o : Upd} (made : Made' o) (s : TmemState) (zero : s.cap = 0) :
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

theorem kept_tmem {o : Upd} (made : Made' o) (s : TmemState) (_ : True) : ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ True := by
  cases made <;> simp only [Upd.eval] <;> first | exact ⟨_,rfl,trivial⟩ | (split <;> exact ⟨_,rfl,trivial⟩)

section
variable (H : Halt C v live wins) (T : Tale v live wins) (O : Object C.H z (Edits C.H u))
include H T

theorem edit_acts : Edits C.H u x → C.H.Reads x ∧ C.H.Writes x ∧ C.H.obj x := fun e => ⟨(edit_facts H T e).1,e.1,(edit_facts H T e).2.2.1⟩

include O

/-- A change writes its update of what it found. -/
theorem edit_value {l : Loc} {o : Upd} {s : TmemState} (ex : Edits C.H u x) (rf : C.H.rf y l x) (hs : C.H.wv y = .tmem s) (upd : C.H.upd? x = some o) :
    C.H.wv x = (o.eval (.tmem s)).getD (.tmem s) := by
  obtain ⟨_,_,_,_,o',made,upd'⟩ := edit_facts H T ex
  obtain rfl := Option.some.inj (upd.symm.trans upd')
  rw [(update_facts upd (by cases made <;> rfl)).2.2.2,
    O.value C.admitted (edit_acts H T) (edit_acts H T ex).2.2 (O.exactBytes _ ex) rf (by rw [hs]; rfl),hs]

/-- **A property the updates keep holds from the change, or the launch, that brings it on.** -/
theorem onward {P : TmemState → Prop} (start : r = z ∨ Edits C.H u r) (first : ∃ s, C.H.wv r = .tmem s ∧ P s)
    (keep : ∀ o, Made' o → ∀ s, P s → ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ P s')
    (which : x = z ∨ Edits C.H u x) (le : x = r ∨ C.H.co r x) : ∃ s, C.H.wv x = .tmem s ∧ P s := by
  have irr := C.admitted.wf.co_irrefl
  have seed (le : z = r ∨ C.H.co r z) : z = r := le.resolve_right fun co =>
    start.elim (fun e => irr _ (e ▸ co)) fun er => O.not_before_seed C.admitted (edit_acts H T) er (.inr co)
  rcases which with rfl | ex
  · rw [seed le]; exact first
  revert le
  refine (time_wf C.admitted (edits_finite (C := C) u)).induction
    (P := fun x => x = r ∨ C.H.co r x → ∃ s, C.H.wv x = .tmem s ∧ P s) ex ?_
  intro x ex ih le
  rcases le with rfl | co
  · exact first
  obtain ⟨read,_,obj⟩ := edit_acts H T ex
  obtain ⟨y,l,rf,which⟩ := O.source C.admitted obj read (O.exactBytes _ ex)
  have le : y = r ∨ C.H.co r y := by
    rcases start with rfl | er
    · exact which.imp id (O.first C.admitted (edit_acts H T))
    · exact (O.bound C.admitted (edit_acts H T) obj (O.exactBytes _ ex) rf er (fun e => irr _ (e ▸ co)) (.inl (.inr (.inl co)))).imp Eq.symm id
  obtain ⟨s,hs,ps⟩ : ∃ s, C.H.wv y = .tmem s ∧ P s := by
    rcases which with rfl | ey
    · rw [seed le]; exact first
    · exact ih y ey (.single (.inr (.inr ⟨l,rf⟩))) le
  obtain ⟨_,_,_,_,o,made,upd⟩ := edit_facts H T ex
  obtain ⟨s',eq,ps'⟩ := keep o made s ps
  exact ⟨s',by rw [edit_value H T O ex rf hs upd,eq],ps'⟩

/-- What a step's change leaves, from what it finds. -/
theorem left_by {o : Upd} (base : C.H.wv z = .tmem TmemState.init) (ed : Edits C.H u x) (upd : C.H.upd? x = some o) :
    ∃ s, C.H.wv x = (o.eval (.tmem s)).getD (.tmem s) := by
  obtain ⟨read,_,obj⟩ := edit_acts H T ed
  obtain ⟨y,l,rf,which⟩ := O.source C.admitted obj read (O.exactBytes _ ed)
  obtain ⟨s,hs,_⟩ := onward H T O (.inl rfl) ⟨_,base,trivial⟩ (fun _ => kept_tmem) which (which.imp id (O.first C.admitted (edit_acts H T)))
  exact ⟨s,edit_value H T O ed rf hs upd⟩

/-- A thread's later change is later in coherence. -/
theorem edit_after (er : Edits C.H u r) (ex : Edits C.H u x) (po : C.H.po r x) (ne : x ≠ r) : C.H.co r x := by
  obtain ⟨read,wr,obj⟩ := edit_acts H T ex
  obtain ⟨y,l,rf,which⟩ := O.source C.admitted obj read (O.exactBytes _ ex)
  have co := C.admitted.rmwAfterSource _ _ _ rf wr
  rcases O.bound C.admitted (edit_acts H T) obj (O.exactBytes _ ex) rf er ne (.inr (.inl po)) with rfl | before
  · exact co
  · exact C.admitted.wf.co_trans _ _ _ before co (O.overlap (O.exactBytes _ er) (O.exactBytes _ ex))
end

variable (H : Halt C v live wins) (T : Tale v live wins)

include H T in
/-- A stopped wait on an allocator, whose answer a change made and no later change undoes. -/
theorem answered {b : C.E} {t : Thread ℓ} {k st m : Nat} {cnd : Cond} {y : Val} (pause : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t (t,k) st (.acc ⟨[.alloc m],.read .weak (.wait cnd) y⟩)) (er : Edits C.H m r)
    {P : TmemState → Prop} (first : ∃ s, C.H.wv r = .tmem s ∧ P s)
    (keep : ∀ o, Made' o → ∀ s, P s → ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ P s')
    (ans : ∀ s, P s → cnd.eval (.tmem s) = some true) : False := by
  obtain ⟨z,O,fz,_⟩ := word_object H T m
  obtain ⟨x,which,wx,fx,latest⟩ := O.latest C.admitted (edit_acts H T) (edits_finite (C := C) m)
  obtain ⟨s,value,ps⟩ := onward H T O (.inr er) first keep which ((latest r er.1 (O.overlap (O.exactBytes _ er) fun _ => Iff.rfl)).imp Eq.symm id)
  have inZ : C.H.In z (.alloc m) := by rw [Exec.In,fz]; exact List.mem_singleton.2 rfl
  have inX := (fx _).mpr inZ
  have fp : C.X.fp b = [.alloc m] := by rw [Exec.fp,ev]; rfl
  have last (w) (hw : C.H.Writes w) (iw : C.H.In w (.alloc m)) : ¬C.H.co x w := fun co => by
    rcases latest w hw ⟨.alloc m,iw,inZ⟩ with rfl | co'
    · exact C.admitted.wf.co_irrefl _ co
    · exact C.admitted.wf.co_irrefl _ (C.admitted.wf.co_trans _ _ _ co co' ⟨_,inX,inX⟩)
  refine Exec.AnswersLast.not_blocked (H := C.H) (b := b) ⟨.tmem s,rfl,⟨x,.alloc m,by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl,
    wx,inX,last⟩,fun w l hb hw iw final => ?_,?_⟩ (C.denied b pause)
  · rw [Exec.In,fp,List.mem_singleton] at hb
    subst hb
    rcases latest w hw ⟨.alloc m,iw,inZ⟩ with rfl | co
    · exact value
    · exact (final x wx inX co).elim
  have none : C.X.grant? b = none := by simp [Exec.grant?,ev]
  rw [none]
  simp [Exec.acc?,ev,Op.mapR,Op.withVal,Op.answers,ans s ps]

end Lachesis.Fp4
