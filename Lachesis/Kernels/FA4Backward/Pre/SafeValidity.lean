import Kernels.FA4Backward.Pre.SafeWait

/-! # Defined accesses outside the paired kernel

Split by the operation and by its footprint, following Router.Sync.Sound.
The only outside dependency is the kind of the value written by a heap
source. A direct load cannot reach a rendezvous counter. -/

namespace Lachesis.Backward
open Front Exec Setup Script
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {e w : H.E} {l : Place}
    {t : S.Thread} {y : Ev Place} {i k : Nat}

/-- Operation and location checks for one event. Only the definition
of a heap read can need another launch. The assertions about writes
have no such premise, including for the source of a later read. -/
structure SimpleAccess (H : History S) (e : H.E) : Prop where
  defined : (∀ w l, H.X.rf w l e → H.X.space l = .global → (H.X.wv w).obj = false) →
    ∀ op ∈ H.X.acc? e, op.2.defined
  phase : ¬H.X.mbUpdate e
  free : H.X.Writes e → (H.X.wv e).owed = false
  blind : H.X.Writes e → ¬H.X.Reads e → ∀ l, H.X.In e l →
    H.X.space l = .global ∨ H.X.space l = .shared
  numeric : H.X.Writes e → ∀ l, H.X.In e l →
    (H.X.space l = .global ∨ H.X.space l = .shared) → ∃ n, H.X.wv e = .num n
  shared_before : ∀ w l, H.X.co w e → ¬H.X.Reads e → H.X.In w l → H.X.In e l →
    H.X.space l = .shared → (H.X.wv w).obj = false
  nonlocal : ∀ l, H.X.In e l → H.X.space l ≠ .local
  lifetime : ∀ l, ¬(H.X.Remote e l ∨ H.X.CancelIn e l)

namespace SimpleAccess

def PlaceOK (H : History S) (e : H.E) (l : Place) : Prop :=
  Auxiliary H e l ∨ (H.X.space l = .global ∨ H.X.space l = .shared) ∧
    (H.X.Writes e → ∃ n, H.X.wv e = .num n) ∧
    (H.X.space l = .shared → H.X.originCta e = H.X.home l ∧
      (∀ w, H.X.rf w l e → (H.X.wv w).obj = false) ∧
      ∀ w, H.X.co w e → H.X.In w l → (H.X.wv w).obj = false)

theorem heap {inputs outputs} (h : HeapEvent D H e t inputs outputs) (hi : H.X.In e l) :
    PlaceOK H e l := by
  have sp := h.space hi
  refine .inr ⟨.inl sp,?_,fun sh => (by cases sp.symm.trans sh)⟩
  intro wr
  obtain ⟨_,_,_,_,v,_,_,ev⟩ := h.writer wr
  exact ⟨v,by simp [wv,acc?,ev]⟩


theorem assemble (th : H.X.IsThread e)
    (placed : ∀ l, H.X.In e l → PlaceOK H e l)
    (defined : (∀ w l, H.X.rf w l e → H.X.space l = .global → (H.X.wv w).obj = false) →
      ∀ op ∈ H.X.acc? e, op.2.defined)
    (phase : ¬H.X.mbUpdate e) (free : H.X.Writes e → (H.X.wv e).owed = false)
    (data : H.X.Writes e → ¬H.X.Reads e → H.X.obj e = false) : SimpleAccess H e := by
  refine ⟨defined,phase,free,?_,?_,?_,?_,?_⟩
  · intro wr nr l hi
    rcases placed l hi with (⟨_,no,_⟩|⟨_,slot⟩)|⟨sp,_⟩
    · exact (no wr).elim
    · exact (Bool.false_ne_true ((data wr nr).symm.trans (slot (.inr wr)).1)).elim
    exact sp
  · intro wr l hi sp
    rcases placed l hi with aux|⟨_,num,_⟩
    · exact (sp.elim aux.not_global aux.not_shared).elim
    exact num wr
  · intro w l co _ hw hi sp
    rcases placed l hi with aux|⟨_,_,sh⟩
    · exact (aux.not_shared sp).elim
    exact (sh sp).2.2 w co hw
  · intro l hi
    rcases placed l hi with (⟨sp,_⟩|⟨sp,_⟩)|⟨sp|sp,_⟩ <;> rw [sp] <;> decide
  intro l
  rintro (⟨_,hi,sp,ne⟩|⟨_,_,_,iss,_⟩)
  · rcases placed l hi with (⟨u,_⟩|⟨u,_⟩)|⟨u,_,sh⟩
    · simp [u] at sp
    · simp [u] at sp
    rcases sp with eq|eq
    · exact ne (sh eq).1
    simp [eq] at u
  obtain ⟨_,_,_,_,ev⟩ := th
  simp [issueOf,ev] at iss


private theorem arg (D : Setup S) (sp : H.X.space l = .param) (rf : H.X.rf w l e) :
    (H.X.wv w).obj = false := by
  obtain ⟨_,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨l',v,hw⟩ := H.parameter D sp rf
  rw [In,fp,hw,List.mem_singleton] at hit
  subst l'
  rw [wv,hw,H.graph.initial_value hw]
  obtain ⟨o,z⟩ := l
  rw [H.graph.space] at sp
  change (o.bind (S.launches[·]?)).elim Space.global (·.d.V.spaceOf z) = .param at sp
  cases o with
  | none => cases sp
  | some k =>
    change (S.launches[k]?.elim Val.leftover fun g => g.ℓ.init g.d z).obj = false
    rw [Option.bind_some] at sp
    cases j : S.launches[k]? with
    | none => rfl
    | some g =>
      rw [j] at sp
      cases z with
      | byte v c b =>
        cases c <;> simp only [Option.elim,KLaunch.init,Loc.init]
        all_goals repeat' split
        all_goals rfl
      | _ => cases sp

theorem direct (D : Setup S) (placed : ∀ l, H.X.In e l → PlaceOK H e l)
    (ev : H.X.ev e = .own t (t,i) k y) (d : Direct y) : SimpleAccess H e := by
  apply assemble ⟨_,_,_,_,ev⟩ placed
  · intro global op mem
    cases y <;> simp [acc?,ev] at mem
    case acc a =>
      subst op
      rcases d a rfl with ⟨v,read⟩|⟨v,write⟩
      · have rd : H.X.Reads e := by simp [Exec.Reads,acc?,ev,read,Op.reads]
        have obj : H.X.obj e = false := by simp [obj,acc?,ev,read,Op.obj]
        have num := H.ok.wf.rv_wf e rd
        obtain ⟨n,hn⟩ : ∃ n, H.X.rv e = .num n := by
          apply num.number
          intro w l rf
          obtain ⟨_,_,_,hit⟩ := H.ok.wf.rf_wf w l e rf
          rcases placed l hit with (⟨sp,_⟩|⟨_,slot⟩)|⟨sp|sp,_,sh⟩
          · exact arg D sp rf
          · exact (Bool.false_ne_true (obj.symm.trans (slot (.inl rd)).1)).elim
          · exact global w l rf sp
          exact (sh sp).2.1 w rf
        simp [rv,acc?,ev,read,Op.rv?] at hn
        simp [read,hn,Op.defined,Val.obj]
      simp [write,Op.defined]
  · cases y <;> simp [mbUpdate,upd?,acc?,ev]
    case acc a =>
      rcases d a rfl with ⟨_,h⟩|⟨_,h⟩ <;> simp [h]
  · intro wr
    cases y <;> simp [Writes,acc?,ev] at wr
    case acc a =>
      rcases d a rfl with ⟨_,h⟩|⟨_,h⟩ <;> simp [h,wv,acc?,ev,Op.writes,Val.owed] at wr ⊢
  · intro wr _
    cases y <;> simp [Writes,acc?,ev] at wr
    case acc a =>
      rcases d a rfl with ⟨_,h⟩|⟨_,h⟩ <;> simp [obj,acc?,ev,h,Op.obj]

theorem counter [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone l]
    (th : H.X.IsThread e) (placed : ∀ l, H.X.In e l → PlaceOK H e l)
    (hit : H.X.In e l) (count : H.X.Counted l) : SimpleAccess H e := by
  have ni : ¬H.X.IsInit e := by
    obtain ⟨_,_,_,_,ev⟩ := th
    exact not_init_own ev
  apply assemble th placed (fun _ _ => count.defined H.graph H.ok hit)
    (free:=fun wr => count.owed H.graph H.ok wr hit)
  · rcases count.acc e hit ni with ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
      simp [mbUpdate,upd?,acc?,ev]
  exact fun wr no => (no (count.reads (.inr wr) ni hit).1).elim

end SimpleAccess
end Lachesis.Backward
#print axioms Lachesis.Backward.SimpleAccess.direct
#print axioms Lachesis.Backward.SimpleAccess.counter
