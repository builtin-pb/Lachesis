import Kernels.FA4Backward.Main.HandleSafeCensus
import Kernels.FA4Backward.Ring.Induction
import Proofs.Kit.Warp.Protect
import Proofs.Kit.Cut
import Proofs.Kit.Launches
import Proofs.Exist.Launches

/-! # A paired allocator's five updates

The grant takes all columns on both sides. The remaining four
updates change disjoint fields, so their exact interleaving need
not be fixed. The only order required below is execution precedence
from the grant to each side's later operations. Atomicity converts
that precedence to coherence via the chain of object reads.
-/

namespace Lachesis.Backward.Main.Alloc
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

inductive Tag where
  | take
  | stop (rank : Fin 2)
  | give (rank : Fin 2)
  deriving DecidableEq

namespace Tag

def update (b : Nat) : Tag → Upd
  | .take => .alloc b 16
  | .stop q => .relinquish q.val
  | .give q => .dealloc q.val 0 16

def test : Tag → Option (Use .thread)
  | .take => some (.wait (.room 16))
  | _ => none

def mark (f : Tag → Bool) (x : Tag) : Tag → Bool :=
  fun y => if y = x then true else f y

private def side (f : Tag → Bool) (q : Fin 2) : TmemState :=
  ⟨if f (.give q) then TmemState.init.sizes else TmemState.init.sizes.set 0 16,
   if f (.stop q) then 0 else 16⟩

def state (f : Tag → Bool) : Val :=
  if f .take then .tmem [side f 0,side f 1] else .tmem [.init,.init]

theorem object (f : Tag → Bool) : (state f).obj := by
  unfold state; split <;> rfl

theorem released (f : Tag → Bool) (all : ∀ q, f (.give q)) :
    (state f).owed = false := by
  unfold state
  split
  · simp only [side,all,↓reduceIte]; rfl
  rfl

theorem transition {x : Tag} {f : Tag → Bool} {b : Nat}
    (first : x = .take → f = fun _ => false)
    (later : x ≠ .take → f .take = true)
    (fresh : f x = false)
    (fit : x = .take → (state f).fits b 16 = true) :
    (x.update b).eval (state f) = some (state (mark f x)) ∧ (x = .take → b = 0) := by
  cases x with
  | take =>
    obtain rfl := first rfl
    have h := fit rfl
    change (Val.tmem [.init,.init]).fits b 16 = true at h
    have lim : allocUnits = 16 := rfl
    simp only [Val.fits,List.all_cons,TmemState.fits,Bool.and_eq_true,decide_eq_true_eq] at h
    have zero : b = 0 := by omega
    subst b
    exact ⟨rfl,fun _ => rfl⟩
  | stop q =>
    have h := later nofun
    refine ⟨?_,nofun⟩
    rw [state,ite_eq_left h,state,ite_eq_left (show mark f (.stop q) .take = true from h)]
    fin_cases q <;> rfl
  | give q =>
    have h := later nofun
    refine ⟨?_,nofun⟩
    rw [state,ite_eq_left h,state,ite_eq_left (show mark f (.give q) .take = true from h)]
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl <;>
      simp only [side,fresh,Bool.false_eq_true,↓reduceIte] <;> rfl

end Tag

variable {S : Launches} {H : History S} {c : Nat} {x y : Tag} {a b p : H.E}

def Changed (H : History S) (c : Nat) (a : H.E) (x : Tag) : Prop :=
  ∃ t : S.Thread, ∃ i b v, H.X.ev a = .own t (t,i) 2
    (.acc ⟨[word c],.rmw .weak (x.update b) x.test v⟩) ∧
      (x = .take → (Cond.room 16).eval v = some true → v.fits b 16 = true)

def Checked (H : History S) (c : Nat) (a : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i k d v, H.X.ev a = .own t (t,i) k
    (.acc ⟨[word c],.read .weak (.wait d) v⟩) ∧ d.obj

structure Updates (H : History S) (c : Nat) : Prop where
  accesses : ∀ a, ¬H.X.IsInit a → H.X.IsMemOp a → H.X.In a (word c) →
    (∃ x, Changed H c a x) ∨ Checked H c a
  once : ∀ ⦃a b x⦄, Changed H c a x → Changed H c b x → a = b
  start : ∀ ⦃a x⦄, Changed H c a x → x ≠ .take →
    ∃ z, Changed H c z .take ∧ H.X.Before z a

theorem Changed.info (h : Changed H c a x) : H.X.Reads a ∧ H.X.Writes a ∧ ¬H.X.IsInit a ∧
    H.X.obj a ∧ H.X.fp a = [word c] := by
  obtain ⟨t,i,b,v,he,_⟩ := h
  have obj : (x.update b).obj := by cases x <;> rfl
  exact ⟨by simp [Reads,acc?,he,Op.reads],by simp [Writes,acc?,he,Op.writes],
    not_init_own he,by simp [Exec.obj,acc?,he,Op.obj,obj],by rw [fp_own he]; rfl⟩

theorem Changed.hit (h : Changed H c a x) : H.X.In a (word c) := by
  rw [In,h.info.2.2.2.2]; exact .head _

theorem Changed.tag (ha : Changed H c a x) (hb : Changed H c a y) : x = y := by
  obtain ⟨_,_,_,_,he,_⟩ := ha
  obtain ⟨_,_,_,_,hf,_⟩ := hb
  have eq := he.symm.trans hf
  cases x <;> cases y <;> simp [Tag.update] at eq ⊢
  all_goals apply Fin.ext; tauto

namespace Updates

theorem writer (ev : Updates H c) (ni : ¬H.X.IsInit a)
    (hw : H.X.Writes a) (hl : H.X.In a (word c)) : ∃ x, Changed H c a x := by
  rcases ev.accesses a ni (.inr hw) hl with h | ⟨_,_,_,_,_,he,_⟩
  · exact h
  simp [Writes,acc?,he,Op.writes] at hw

theorem info (ev : Updates H c) (ni : ¬H.X.IsInit a)
    (hm : H.X.IsMemOp a) (hl : H.X.In a (word c)) :
    H.X.Reads a ∧ H.X.obj a ∧ H.X.fp a = [word c] := by
  rcases ev.accesses a ni hm hl with ⟨_,h⟩ | ⟨_,_,_,_,_,he,obj⟩
  · exact ⟨h.info.1,h.info.2.2.2⟩
  exact ⟨by simp [Reads,acc?,he,Op.reads],by simp [Exec.obj,acc?,he,Op.obj,obj],
    by rw [fp_own he]; rfl⟩

theorem atomic (ev : Updates H c) (ha : H.X.IsMemOp a) (hb : H.X.IsMemOp b)
    (na : ¬H.X.IsInit a) (nb : ¬H.X.IsInit b) (la : H.X.In a (word c))
    (lb : H.X.In b (word c)) : H.X.AtomicWith a b := by
  obtain ⟨_,oa,fa⟩ := ev.info na ha la
  obtain ⟨_,ob,fb⟩ := ev.info nb hb lb
  exact .inr ⟨oa,ob,fun _ => by rw [In,In,fa,fb]⟩

theorem cut (ev : Updates H c) (ha : Changed H c a x) (hb : Changed H c b y)
    (rf : H.X.rf p (word c) b) : H.X.co a b ↔ a = p ∨ H.X.co a p := by
  obtain ⟨wp,_,lp,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨co,hat⟩ := H.ok.rmw_source rf hb.info.2.1
  constructor
  · intro h
    by_cases eq : a = p
    · exact .inl eq
    refine .inr ((H.ok.wf.co_total a p ha.info.2.1 wp ⟨_,ha.hit,lp⟩ eq).resolve_right ?_)
    exact fun back => hat a (ev.atomic (.inl ha.info.1) (.inl hb.info.1)
      ha.info.2.2.1 hb.info.2.2.1 ha.hit hb.hit) ⟨back,h⟩
  rintro (rfl | h)
  · exact co
  exact H.ok.wf.co_trans _ _ _ h co ⟨_,ha.hit,hb.hit⟩

private theorem chain (ev : Updates H c) (ha : Changed H c a x)
    (hb : Changed H c b y) (co : H.X.co a b) : H.X.Before a b := by
  refine Ring.Plan.Protocol.induct_before H.ok H.graph.finite_noninitial
    (P:=fun b => ∀ y, Changed H c b y → H.X.co a b → H.X.Before a b) ?_ b y hb co
  intro z ih t hz h
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total z _ hz.info.1 hz.hit
  have link : H.X.Before w z := .single (.inr (.inr ⟨_,rf⟩))
  rcases (ev.cut ha hz rf).mp h with rfl | before
  · exact link
  obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have ni : ¬H.X.IsInit w := fun h => H.ok.co_cycle before (H.ok.wf.co_init _ _ h
    ha.info.2.1 ⟨_,hl,ha.hit⟩ (by rintro rfl; exact H.ok.wf.co_irrefl _ before))
  obtain ⟨u,hu⟩ := ev.writer ni hw hl
  exact (ih w link ni u hu before).trans link

theorem leads (ev : Updates H c) (ha : Changed H c a x) (hne : x ≠ .take) :
    ∃ z, Changed H c z .take ∧ H.X.co z a := by
  obtain ⟨z,hz,lt⟩ := ev.start ha hne
  have ne : z ≠ a := by rintro rfl; exact hne (ha.tag hz)
  refine ⟨z,hz,(H.ok.wf.co_total _ _ hz.info.2.1 ha.info.2.1 ⟨_,hz.hit,ha.hit⟩ ne).resolve_right ?_⟩
  exact fun co => H.ok.time.1 _ (lt.trans (ev.chain ha hz co))

end Updates
end Lachesis.Backward.Main.Alloc

#print axioms Lachesis.Backward.Main.Alloc.Tag.transition
#print axioms Lachesis.Backward.Main.Alloc.Updates.leads
