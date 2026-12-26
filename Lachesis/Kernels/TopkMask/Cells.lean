import Kernels.TopkMask.ShapeTrace
import Kernels.TopkMask.Values
import Kernels.TopkMask.LaneResource

/-! # Separating data from resources

First remove the two possible resource words. Every other read of
this text returns a number. Induction uses the model's No Thin Air
order on the finite set of thread events, so no coherence order or
initialization hypothesis for unused shared memory is needed. -/

namespace Lachesis.TopkMask.History
open Front Exec

variable {S : Launches} (H : History S) {e a : H.E} {l : Option Nat × Loc}

/-- A noninitial event in a history has a thread. -/
theorem participant (hi : ¬H.X.IsInit e) : ∃ t i k x, H.X.ev e = .own t (t,i) k x := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  rcases Prog.name_cases hn H.noUnits e with ⟨_,_,h⟩|⟨_,_,_,_,_,_,_,h⟩
  · exact (hi ⟨_,_,h⟩).elim
  · exact ⟨_,_,_,_,h⟩

theorem mem (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) :
    ∃ t i k, ∃ a : Access (Option Nat × Loc) Empty .thread, H.X.ev e = .own t (t,i) k (.acc a) := by
  obtain ⟨t,i,k,x,he⟩ := H.participant hi
  cases x with
  | acc a => exact ⟨_,_,_,_,he⟩
  | _ => simp [IsMemOp,Reads,Writes,acc?,he] at hm

theorem resources : H.Resources := by
  intro e l hs hi hm hl
  obtain ⟨t,i,k,a,he⟩ := H.mem hi hm
  obtain ⟨r,hr,h,j,hj⟩ := H.shape he
  rcases h hj with ⟨win,_⟩|⟨m,p,meet⟩
  · exact ((H.byte_of he win hl).data hs).elim
  · exact ⟨_,_,_,_,_,_,_,_,he,hr,meet,hj⟩

theorem scalar (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (hl : H.X.In e l)
    (hs : H.X.space l ≠ .res) :
    ∃ t i k, ∃ a : Access (Option Nat × Loc) Empty .thread,
      H.X.ev e = .own t (t,i) k (.acc a) ∧ Window t a.fp ∧ Scalar a.op := by
  obtain ⟨t,i,k,a,he⟩ := H.mem hi hm
  obtain ⟨r,hr,h,j,hj⟩ := H.shape he
  rcases h hj with h|⟨m,p,meet⟩
  · exact ⟨_,_,_,_,he,h.1,h.2.1⟩
  · exact (hs (meet.space H he hj hl)).elim

theorem before_induction {P : H.E → Prop}
    (step : ∀ e, ¬H.X.IsInit e →
      (∀ w l, H.X.rf w l e → ¬H.X.IsInit w → P w) → P e) (hi : ¬H.X.IsInit a) : P a := by
  let U := {e : H.E // ¬H.X.IsInit e}
  have fin : {e | ¬H.X.IsInit e}.Finite := by
    apply H.graph.finite_own
    intro e h
    obtain ⟨_,_,_,_,he⟩ := H.participant h
    exact ⟨_,_,_,_,he⟩
  let : Finite U := fin.to_subtype
  let R := fun x y : U => H.X.Before x.val y.val
  let : IsTrans U R := ⟨fun _ _ _ a b => Relation.TransGen.trans a b⟩
  let : Std.Irrefl R := ⟨fun _ => H.ok.noThinAir _⟩
  suffices ∀ u : U, P u.val from this ⟨_,hi⟩
  intro u
  induction u using (Finite.wellFounded_of_trans_of_irrefl R).induction with
  | h u ih =>
    refine step _ u.property ?_
    intro w l hw hi
    exact ih ⟨w,hi⟩ (.single (.inr (.inr ⟨l,hw⟩)))

theorem init_at {t : S.Thread} (b : H.Byte t l)
    (hi : H.X.IsInit e) (hl : H.X.In e l) : (H.X.wv e).obj = false := by
  obtain ⟨u,v,he⟩ := hi
  have eq : l = u := by simpa [In,fp,he] using hl
  subst u
  rw [wv,he,H.graph.initial_value he]
  exact b.init

theorem scalar_value (hi : ¬H.X.IsInit a) :
    ∀ {t i k ls op}, H.X.ev a = .own t (t,i) k (.acc ⟨ls,op⟩) →
      Window t ls → Scalar op →
      (∀ op ∈ H.X.acc? a, op.2.defined = true) ∧ (∃ n, H.X.wv a = .num n) := by
  apply H.before_induction _ hi
  intro e _ ih t i k ls op he win sc
  refine (sc.access he).2 fun hr => (H.ok.wf.rv_wf _ hr).number ?_
  intro w l rf
  obtain ⟨hw,_,hl,hl'⟩ := H.ok.wf.rf_wf _ _ _ rf
  have b := H.byte_of he win hl'
  by_cases init : H.X.IsInit w
  · exact H.init_at b init hl
  obtain ⟨_,_,_,_,ew,x,y⟩ := H.scalar init (.inr hw) hl b.data
  obtain ⟨_,eq⟩ := (ih w l rf init ew x y).2
  rw [eq]
  rfl

theorem no_phase : ¬H.X.UnwaitedPhase := by
  rintro ⟨a,upd,_⟩
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  rcases Prog.name_cases hn H.noUnits a with ⟨_,_,h⟩|⟨t,i,k,_,x,_,_,h⟩
  · simp [mbUpdate,upd?,acc?,h] at upd
  cases x with
  | acc v =>
    obtain ⟨z,hz,hq,j,hj⟩ := H.shape h
    rcases hq hj with ⟨_,s,_⟩|⟨_,_,meet⟩
    · exact (s.access h).1 upd
    obtain ⟨_,rfl|rfl|rfl|rfl⟩ := meet.access hj <;>
      simp [mbUpdate,upd?,acc?,h,Op.mapR] at upd
  | _ => simp [mbUpdate,upd?,acc?,h] at upd

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.scalar_value
#print axioms Lachesis.TopkMask.History.no_phase
