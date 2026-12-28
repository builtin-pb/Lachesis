import Kernels.FA4Backward.Main.ComputeValueTouch
import Kernels.FA4Backward.GlobalFeed

/-! # The three kinds of access to tensor cells

A grant first sees the unheld marker and leaves the leftover marker.
Freeing a block sees non-object inputs, including columns which the
arithmetic may leave unused, and restores the unheld marker. An
ordinary read, in contrast, needs an intervening numerical writer. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {e a b r w : H.E} {l : Place}

def CellPlace (l : Place) := ∃ c r n, l = (some 1,.cell c r n)

def Opens (H : History S) (e : H.E) :=
  ∃ t i k fp n v, H.X.ev e = .own t i k (.acc ⟨fp,.rmw .weak (.alloc n 16) none v⟩)

def Closes (H : History S) (e : H.E) :=
  ∃ t i k fp q v, H.X.ev e = .own t i k (.acc ⟨fp,.rmw .weak (.dealloc q 0 16) none v⟩)

def Payload (H : History S) (e : H.E) :=
  H.X.Data e ∧ (H.X.Writes e → ∃ n, H.X.wv e = .num n) ∧ (H.X.Reads e → ¬H.X.Writes e)

def Visit (H : History S) (e : H.E) (l : Place) :=
  ¬H.X.IsInit e ∧ H.X.IsMemOp e ∧ H.X.In e l

structure Endpoints (H : History S) : Prop where
  classify : ∀ ⦃e l⦄, CellPlace l → Visit H e l → Opens H e ∨ Payload H e ∨ Closes H e
  opened : ∀ ⦃e l⦄, CellPlace l → Visit H e l → ¬Opens H e →
    ∃ a, Opens H a ∧ H.X.In a l ∧ H.X.Cause a e
  first : ∀ ⦃a e l⦄, CellPlace l → Opens H a → H.X.In a l → Visit H e l →
    a ≠ e → H.X.Cause a e
  last : ∀ ⦃e b l⦄, CellPlace l → Closes H b → H.X.In b l → Visit H e l →
    e ≠ b → H.X.Cause e b
  one : ∀ ⦃a b l⦄, CellPlace l → Closes H a → Closes H b → H.X.In a l → H.X.In b l → a = b
  cells : ∀ ⦃e l k⦄, CellPlace l → Visit H e l → H.X.In e k → CellPlace k

theorem Opens.facts (h : Opens H e) :
    ¬H.X.IsInit e ∧ H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e = true ∧ ¬H.X.strong e := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := h
  exact ⟨by simp [IsInit,ev],by rw [Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,
    by rw [obj,acc?,ev]; rfl,by simp [strong,scope?,acc?,ev,Op.scope?,Op.mapR]⟩

theorem Closes.facts (h : Closes H e) :
    ¬H.X.IsInit e ∧ H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e = true ∧ ¬H.X.strong e := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := h
  exact ⟨by simp [IsInit,ev],by rw [Reads,acc?,ev]; rfl,by rw [Writes,acc?,ev]; rfl,
    by rw [obj,acc?,ev]; rfl,by simp [strong,scope?,acc?,ev,Op.scope?,Op.mapR]⟩

variable (D : Setup S) (ev : Endpoints H)

include D ev in
theorem Endpoints.grant (cell : CellPlace l) (atL : H.X.In e l) (take : Opens H e) :
    H.X.rv e = .unheld := by
  have source (a k) (rf : H.X.rf a k e) : H.X.wv a = .unheld := by
    obtain ⟨wr,rd,hit,read⟩ := H.ok.wf.rf_wf a k e rf
    have whereAt := ev.cells cell ⟨take.facts.1,.inl rd,atL⟩ read
    by_cases init : H.X.IsInit a
    · rw [History.init_at init hit]
      obtain ⟨c,r,n,rfl⟩ := whereAt
      exact Launches.init_word (S:=S) ⟨1,by simp [D.ls]⟩ (l:=.cell c r n) nofun
    exact (H.ok.not_cause_rf rf (ev.first whereAt take read ⟨init,.inr wr,hit⟩
      (by rintro rfl; exact H.ok.rf_self rf init))).elim
  have rd := take.facts.2.1
  obtain ⟨u,rf⟩ := H.ok.wf.rf_total _ _ rd atL
  have ans := H.ok.wf.rv_wf _ rd
  obtain ⟨a,k,r,v⟩ := ans.object_source (ans.obj_of rf (by rw [source u l rf]; rfl))
  exact v.symm.trans (source a k r)

include D ev in
theorem Endpoints.alloc_data (cell : CellPlace l) (atL : H.X.In e l) (take : Opens H e) :
    H.X.wv e = .leftover ∧ ∀ op ∈ H.X.acc? e, op.2.defined := by
  have hr := ev.grant (D:=D) cell atL take
  obtain ⟨_,_,_,_,_,v,ev⟩ := take
  obtain rfl : v = .unheld := by simpa [rv,acc?,ev,Op.rv?,Op.mapR] using hr
  exact ⟨by rw [wv,acc?,ev]; rfl,fun op h => by
    simp [acc?,ev,Op.mapR] at h; subst op; rfl⟩

include D ev in
theorem Endpoints.freed (cell : CellPlace l) (atL : H.X.In e l) (give : Closes H e) :
    ∃ n, H.X.rv e = .num n := by
  obtain ⟨ni,rd,_⟩ := give.facts
  have ng : ¬Opens H e := by
    obtain ⟨_,_,_,_,_,_,a⟩ := give
    rintro ⟨_,_,_,_,_,_,b⟩
    rw [a] at b
    cases b
  apply (H.ok.wf.rv_wf _ rd).number
  intro y k rf
  obtain ⟨wr,_,hit,read⟩ := H.ok.wf.rf_wf y k e rf
  have whereAt := ev.cells cell ⟨ni,.inl rd,atL⟩ read
  obtain ⟨a,hg,loc,ca⟩ := ev.opened whereAt ⟨ni,.inl rd,read⟩ ng
  have ne : a ≠ e := fun eq => ng (eq ▸ hg)
  by_cases init : H.X.IsInit y
  · exact (H.ok.no_read_init rf init hg.facts.2.2.1 loc hg.facts.1 ne ca).elim
  rcases ev.classify whereAt ⟨init,.inr wr,hit⟩ with take|num|free
  · rw [(ev.alloc_data (D:=D) whereAt hit take).1]; rfl
  · obtain ⟨_,eq⟩ := num.2.1 wr
    rw [eq]; rfl
  obtain rfl := ev.one whereAt free give hit read
  exact (H.ok.rf_self rf init).elim

include D ev in
theorem Endpoints.free_data (cell : CellPlace l) (atL : H.X.In e l) (give : Closes H e) :
    H.X.wv e = .unheld ∧ ∀ op ∈ H.X.acc? e, op.2.defined := by
  obtain ⟨n,hr⟩ := ev.freed (D:=D) cell atL give
  obtain ⟨_,_,_,_,_,v,ev⟩ := give
  obtain rfl : v = .num n := by simpa [rv,acc?,ev,Op.rv?,Op.mapR] using hr
  exact ⟨by rw [wv,acc?,ev]; rfl,fun op h => by
    simp [acc?,ev,Op.mapR] at h; subst op; rfl⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Endpoints.alloc_data
#print axioms Lachesis.Backward.Main.Tensor.Endpoints.free_data
