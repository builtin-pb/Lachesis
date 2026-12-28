import Kernels.FA4SplitContext.CorrQueryTrace
import Kernels.FA4SplitContext.CorrVisible

/-! # A loader credit or a completion contributes exactly once -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Exec Prepare Tile Loader Classical
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e e' z : H.E} {k x u b q i j d s : Nat}
  {r : Record} {y : Ev Location} {w : Entry Location} {v : State}
  {P : Combine.Path H t (Loader.active c p f t b) v 89547}
  {ls ld lf : List Location}

noncomputable def count (H : History c S p f a) (e : H.E) :=
  if H.X.IsThread e then 1 else 0

noncomputable def delta (H : History c S p f a) (e : H.E) : Int :=
  65536 * (count H e : Int) - 16384

def Payment (H : History c S p f a) (e : H.E) :=
  H.X.wv e = (Upd.mbStep (count H e) (delta H e) (H.X.rv e)).getD (H.X.rv e)

def Charged (P : Combine.Path H t (Loader.active c p f t b) v 89547)
    (q : Nat) (own : Bool) (e : H.E) :=
  Payment H e ∧ count H e = (if own then 1 else 0) ∧
    ∃ k, Combine.Point P k q ∧ ∀ name : H.E → Name S.Thread Location,
      (∀ a, S.prog.evAt H.runs (name a) = some ((H.X.ev a).mapE name)) →
      name e = if own then .own t k 0 0 else .unit t k 0 2

theorem Charged.unique {own} (a : Charged P q own e) (b : Charged P q own e') : e=e' := by
  obtain ⟨_,_,_,pa,tag⟩ := a
  obtain ⟨_,_,_,pb,tag'⟩ := b
  obtain rfl := pa.same_index pb
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact inj ((tag name hn).trans (tag' name hn).symm)

private theorem same (eq : shared x (8*u) 8 = shared x (8*s) 8) : u=s := by
  have first := congrArg (fun ls : List Location => ls[0]?) eq
  change some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (8*u+0)) =
    some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (8*s+0)) at first
  simp at first
  omega

theorem Pays.credit (pay : Pays H t.2.1.val u e z y)
    (mk : Marked H t k z y)
    (pt : Combine.Point P k q) (get : (Loader.active c p f t b)[q]?=some w)
    (op : Opening t.2.1.val s w) :
    u=s ∧ e=z ∧ Charged P q true e := by
  obtain ⟨r,hr,_⟩ := mk.need
  obtain ⟨pc,rfl⟩ := op
  obtain ⟨v,rfl⟩ := pt.shape get hr
  rcases pay with ⟨rfl,n,tx,v',rfl⟩|⟨_,_,_,ev⟩
  · have hm := mk.own hr
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,
      Ev.acc.injEq,Access.mk.injEq,Op.rmw.injEq,Upd.mb.injEq,true_and] at hm
    obtain ⟨fp,⟨rfl,rfl⟩,rfl⟩ := hm
    obtain rfl := same fp
    have cost : count H e=1 := if_pos (show H.X.IsThread e from ⟨_,_,_,_,mk.ev⟩)
    refine ⟨rfl,rfl,?_,cost,k,pt,?_⟩
    · rw [Payment,delta,cost,wv,rv,acc?,mk.ev]
      rfl
    intro name hn
    obtain ⟨_,j,eq,tag,own⟩ := Prog.own_name hn mk.ev
    cases eq
    cases j
    · exact tag
    simp [ownAt,hr] at own
  obtain ⟨_,mem,_⟩ := mk.in_unit hr ev
  simp at mem

set_option maxHeartbeats 1000000 in
private theorem at_signal {raw vu vw : Val} {n : Nat} {tx : Int}
    (mk : Marked H t k z (.issue .bulkMb))
    (hr : (H.runs t)[k]?=some (tileRec ls ld (shared t.2.1.val (8*s) 8) lf 16384 vu vw))
    (ev : H.X.ev e = .unit z (.signal (shared t.2.1.val (8*u) 8) (.mb n tx) raw))
    (name : H.E → Name S.Thread Location)
    (hn : ∀ a, S.prog.evAt H.runs (name a) = some ((H.X.ev a).mapE name)) :
    u=s ∧ n=0 ∧ tx=(-16384) ∧ name e=.unit t k 0 2 := by
  obtain ⟨_,idx,eq,named,_⟩ := Prog.own_name hn mk.ev
  cases eq
  obtain ⟨_,_,d,j,r,g,tag,get,hg,link,op⟩ := Prog.unit_name hn ev
  cases named.symm.trans link
  cases get.symm.trans hr
  cases idx
  swap
  · simp [tileRec] at hg
  have at_ : j<4 := by
    simp only [tileRec,List.getElem?_cons_zero,Option.bind_some] at hg
    have := (List.getElem?_eq_some_iff.mp hg).1
    split at this <;> simp at this <;> omega
  interval_cases j
  all_goals
    simp only [tileRec,List.getElem?_cons_zero,Option.bind_some,
      List.cons_append,List.nil_append,List.getElem?_cons_succ] at hg
    try split at hg
    all_goals simp at hg
    all_goals subst g
    all_goals simp only [Access.signal,Op.mapR,Access.mk.injEq,Op.rmw.injEq,Upd.mb.injEq,
      true_and] at op
    all_goals try contradiction
  all_goals obtain ⟨fp,⟨rfl,rfl⟩,_⟩ := op
  all_goals exact ⟨same fp,rfl,rfl,tag⟩

theorem Pays.signal (pay : Pays H t.2.1.val u e z y)
    (mk : Marked H t k z y)
    (pt : Combine.Point P k q) (get : (Loader.active c p f t b)[q]?=some w)
    (op : Slice c p.ℓ t.2.1.val s d w) :
    u=s ∧ Charged P q false e := by
  obtain ⟨r,hr,_⟩ := mk.need
  obtain ⟨pc,row,head,rfl⟩ := op
  obtain ⟨v,w,rfl⟩ := pt.shape get hr
  have mem := mk.own hr
  simp only [tileRec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at mem
  subst y
  rcases pay with ⟨_,_,_,_,bad⟩ | ⟨n,tx,v,ev⟩
  · cases bad
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨rfl,rfl,rfl,_⟩ := at_signal mk hr ev name hn
  have cost : count H e=0 := if_neg (show ¬ H.X.IsThread e by
    rintro ⟨_,_,_,_,who⟩
    cases ev.symm.trans who)
  refine ⟨rfl,?_,cost,k,pt,?_⟩
  · rw [Payment,delta,cost,wv,rv,acc?,ev]
    rfl
  exact fun name hn => (at_signal mk hr ev name hn).2.2.2

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.Pays.signal
