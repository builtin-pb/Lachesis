import Kernels.SpeculativeTree.ChunkSchedule
import Kernels.SpeculativeTree.ChunkTables

/-! # No first failing meeting

Even if a peer continues past an error, a conflicting offer from
its continuation would require a strictly earlier failing meeting.
Use the Dispatch argument at the stronger cut of ChunkSchedule. -/
namespace Lachesis.SpeculativeTree.Meet
open Front Warp
open AllReduce.Meet (advance through)

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread}
    {r : Record} {l : Location} {o : Offer} {ins : Offers}
    {sites : Sites} {cap : Nat → Prop}

/-- The portion of a preferred path used to compare meetings. Both
one fixed read predicate and the final grid's phase-by-phase predicates
give this interface. -/
structure Gate (H : History S programs n calls) (t : S.Thread)
    extends Track (S.prog.env t) (fun _ => True) where
  cut : Nat
  le : cut ≤ (H.runs t).length
  agree : ∀ i, i < cut → (H.runs t)[i]? = some (recd i)
  running : ∀ i, i < cut → ¬Exited (S.prog.env t) (state i)
  suffix : ∃ z, Issues (S.prog.env t) (state cut) ((H.runs t).drop cut) z
  boundary : ∀ r, (H.runs t)[cut]? = some r →
    recd cut = r ∨ ∃ z, Valid (S.prog.env t) (state cut) r z

def Gate.ofPrefix {allow : Record → Prop} (P : H.Prefix t allow) : Gate H t :=
  ⟨⟨P.state,P.recd,P.next,fun _ _ => trivial⟩,P.cut,P.le,P.agree,P.running,P.suffix,P.boundary⟩

def Gate.Scheduled (sites : Sites) (cap : Nat → Prop) (P : Gate H t) : Prop :=
  ∀ i, ¬Exited (S.prog.env t) (P.state i) → i ≤ P.cut → cap (P.state i).meets →
    Regular (S := S) sites t (P.recd i)

def Match (P : ∀ t, Gate H t) (t : S.Thread) (l : Location) (ins : Offers) : Prop :=
  ∀ q : Fin 32, ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
    u.2.2.val/32 = t.2.2.val/32 ∧ (S.prog.env u).lane = q ∧
    ∃ i ≤ (P u).cut, i < (H.runs u).length ∧ ∃ x a, MeetR ((P u).recd i) l x a ∧ ins q = some x

def Bad (P : ∀ t, Gate H t) (t : S.Thread) : Prop :=
  ∃ r l o ins, (H.runs t)[(P t).cut]? = some r ∧
    (r.own[0]?).bind (·[0]?) = some (.meet l o ins) ∧
    (r.fails = false → Match P t l ins → False)

variable {P : Gate H t}

theorem boundary (plan : Gate.Scheduled sites cap P) (hc : cap (P.state P.cut).meets)
    (hr : (H.runs t)[P.cut]? = some r) (hit : MeetR r l o ins) :
    l = (S.prog.env t).meet full (P.state P.cut).meets ∧
    Compatible (S := S) t (sites t.1.val (t.2.2.val/32) (P.state P.cut).meets) o ∧
    (∃ z, Valid (S.prog.env t) (P.state P.cut) r z) ∧
    Posted (S:=S) t o.arg r ∧ ∃ a, MeetR (P.recd P.cut) l o a := by
  obtain ⟨z,hz⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at hz
  obtain ⟨b,step,_⟩ := hz
  have live : ¬Exited (S.prog.env t) (P.state P.cut) := by
    intro dead
    rcases step with v|f
    · rw [Valid,show (S.prog.env t).code[_]? = none from dead] at v
      exact v
    · exact f.noStep.1 dead
  have here := plan P.cut live le_rfl hc
  have actual : ∃ z, Valid (S.prog.env t) (P.state P.cut) r z := by
    rcases P.boundary _ hr with eq|v
    · rw [eq] at here
      rcases step with h|f
      · exact ⟨_,h⟩
      exact (Bool.false_ne_true ((here l o ins hit).1.symm.trans f.fail)).elim
    exact v
  obtain ⟨w,v⟩ := actual
  obtain ⟨g,i,ln,st⟩ := stepFacts v
  obtain ⟨mask,on_,el,site0,arg,_⟩ := st.meet _ _ _ hit
  have act := P.toTrack.valid (i := P.cut) ⟨_,_,v⟩
  obtain ⟨g',i',ln',st'⟩ := stepFacts act
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (ln'.symm.trans ln))
  subst g i
  obtain ⟨o',ins',mv⟩ := st'.fires on_ mask
  rw [← el] at mv
  obtain ⟨-,m,at_,good⟩ := here _ _ _ mv
  obtain ⟨-,-,-,site1,arg',-⟩ := st'.meet _ _ _ mv
  have meq := el.symm.trans at_
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at meq
  obtain rfl : m = (P.state P.cut).meets := by omega
  obtain ⟨arg1,post⟩ := posts H ln' v hit
  have arg2 := (posts H ln' act mv).1
  obtain rfl : o = o' := by
    have he := site0.trans site1.symm
    have ha := Option.some.inj (arg1.symm.trans arg2)
    cases o; cases o'; simp only [Offer.mk.injEq]; exact ⟨he,ha⟩
  exact ⟨at_,good,⟨_,v⟩,post,_,mv⟩

theorem past {x ins' i k j l'} (hr : (H.runs t)[P.cut]? = some r)
    (hit : MeetR r l' o ins) (later : P.cut < i) {m mask} (hl : l = (S.prog.env t).meet mask m)
    (hm : ownAt H.runs t i k j = some (.meet l x ins')) : (P.state P.cut).meets < m := by
  obtain ⟨z,post⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at post
  obtain ⟨b,step,rest⟩ := post
  obtain ⟨_,_,inc⟩ := advance step hit
  obtain ⟨r,hi,hx⟩ := Option.bind_eq_some_iff.mp hm
  have at_ : ((H.runs t).drop (P.cut+1))[i-(P.cut+1)]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le later]; exact hi
  obtain ⟨a,d,pre,step',-⟩ := issues_at rest at_
  obtain ⟨m₂,eq₂,-⟩ := advance step' (l := l) (o := x) (ins := ins') ⟨k,j,hx⟩
  have le := through pre
  have eq := hl.symm.trans eq₂
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  omega

private theorem num_eq {u : S.Thread} {mask mask' a b : Nat}
    (h : (S.prog.env u).meet mask a = (S.prog.env t).meet mask' b) :
    u.1.val = t.1.val ∧ u.2.2.val/32 = t.2.2.val/32 ∧ a = b := by
  simp only [History.meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at h
  tauto

private theorem same {u : S.Thread} {m}
    (h : (S.prog.env u).meet full m = (S.prog.env t).meet full m)
    (p : Compatible (S := S) u (sites u.1.val (u.2.2.val/32) m) o) :
    Compatible (S := S) t (sites t.1.val (t.2.2.val/32) m) o := by
  obtain ⟨hk,hw,_⟩ := num_eq h
  rw [hk,hw] at p
  refine ⟨p.1,fun hb => p.2 ?_⟩
  have eq : (S.prog.env u).code = (S.prog.env t).code := by
    obtain ⟨a,b,c⟩ := t
    obtain ⟨i,j,k⟩ := u
    obtain rfl : a = i := Fin.ext hk.symm
    simp only [Launches.prog]
    split <;> rfl
  rw [IsBar,eq]
  exact hb

theorem complete_prefix (P : ∀ t, Gate H t)
    (launch cta warpId : Nat) (present : ∀ t : S.Thread, t.1.val = launch → H.Present t)
    (down : ∀ i j, i ≤ j → cap j → cap i)
    (plans : ∀ t : S.Thread, t.1.val = launch → t.2.1.val = cta → Gate.Scheduled sites cap (P t))
    (ok : ∀ t : S.Thread, t.1.val = launch → t.2.1.val = cta → t.2.2.val/32 = warpId → cap ((P t).state (P t).cut).meets →
      (P t).cut < (H.runs t).length → Bad P t)
    (m : Nat) (t : S.Thread) (ht : t.1.val = launch) (ct : t.2.1.val = cta) (wt : t.2.2.val/32 = warpId)
    (num : ((P t).state (P t).cut).meets = m) (hc : cap m) :
    (P t).cut = (H.runs t).length := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    apply (P t).le.eq_or_lt.resolve_right
    intro short
    obtain ⟨r,l,o,ins,hr,hit,bad⟩ := ok t ht ct wt (num.symm ▸ hc) short
    obtain ⟨hl,exp,⟨z,v⟩,post,_⟩ := boundary (plans t ht ct) (num.symm ▸ hc) hr
      (l:=l) (o:=o) (ins:=ins) ⟨0,0,hit⟩
    suffices actual : ∀ i x, ins i = some x →
        Compatible (S:=S) t (sites t.1.val (t.2.2.val/32) ((P t).state (P t).cut).meets) x ∧
        ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
          u.2.2.val/32 = t.2.2.val/32 ∧ (S.prog.env u).lane = i ∧
          ∃ j ≤ (P u).cut, j < (H.runs u).length ∧ ∃ a, MeetR ((P u).recd j) l x a by
      have yes := unfailed (present t ht) hr hit v hl exp (fun i x h => (actual i x h).1)
      apply bad yes
      have nr : r ≠ refused l o ins := by intro eq; rw [eq] at yes; cases yes
      have all := (post.covered (H:=H) (fun _ _ _ h => present t ht h) hr hit hl nr).2
      intro q
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (all q)
      obtain ⟨u,hk,hc,hw,hq,j,hj,jlen,a,ha⟩ := (actual q x hx).2
      exact ⟨u,hk,hc,hw,hq,j,hj,jlen,x,a,ha,hx⟩
    rw [num] at hl ⊢
    intro i x hx
    have at_ : ownAt H.runs t (P t).cut 0 0 = some (.meet l o ins) := by
      rw [ownAt,hr]; exact hit
    obtain ⟨u,b,k,j,ys,hw,lane⟩ := (H.issued.2.1 t _ _ _ l o ins at_ i x).mp hx
    obtain ⟨r,hb,hx'⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨_,hz⟩ := H.issued.1 u
    obtain ⟨s,d,_,step,_⟩ := issues_at hz hb
    obtain ⟨mask,eq,_⟩ := advance step (l := l) (o := x) (ins := ys) ⟨k,j,hx'⟩
    obtain ⟨id,warp,ord⟩ := num_eq (eq.symm.trans hl)
    have hu := id.trans ht
    have cu : u.2.1.val = cta := by
      have h := eq.symm.trans hl
      simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at h
      exact h.2.1.trans ct
    rcases lt_or_ge b (P u).cut with lt|ge
    · have he := Option.some.inj (hb.symm.trans ((P u).agree b lt))
      have off : MeetR ((P u).recd b) l x ys := ⟨k,j,by rw [← he]; exact hx'⟩
      obtain ⟨mask',eq',_⟩ := advance ((P u).next b ((P u).running b lt)) off
      have ord' := (num_eq (eq'.symm.trans hl)).2.2
      obtain ⟨-,q,loc,pe⟩ := plans u hu cu b ((P u).running b lt) lt.le (ord'.symm ▸ hc) _ _ _ off
      obtain rfl := (num_eq (loc.symm.trans hl)).2.2
      exact ⟨same (loc.symm.trans hl) pe,u,Fin.ext id,cu.trans ct.symm,warp,lane,b,lt.le,(List.getElem?_eq_some_iff.mp hb).1,ys,off⟩
    obtain ⟨w,tail⟩ := (P u).suffix
    have at_b : ((H.runs u).drop (P u).cut)[b-(P u).cut]? = some r := by
      rw [List.getElem?_drop,Nat.add_sub_of_le ge]; exact hb
    obtain ⟨_,_,pre,step',_⟩ := issues_at tail at_b
    obtain ⟨_,el,-⟩ := advance step' (l := l) (o := x) (ins := ys) ⟨k,j,hx'⟩
    have le := (through pre).trans_eq (num_eq (el.symm.trans hl)).2.2
    have cut := down _ _ le hc
    have short' := ge.trans_lt (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨r',l',o',ins',hr',hit',bad'⟩ := ok u hu cu (warp.trans wt) cut short'
    rcases ge.eq_or_lt with eqcut|gt
    · subst b
      have obj : MeetR r' l x ys :=
        ⟨k,j,by rw [← Option.some.inj (hb.symm.trans hr')]; exact hx'⟩
      obtain ⟨loc,pe,_,_,a,off⟩ := boundary (plans u hu cu) cut hr' obj
      have ord' := (num_eq (loc.symm.trans hl)).2.2
      rw [ord'] at loc pe
      exact ⟨same (loc.symm.trans hl) pe,u,Fin.ext id,cu.trans ct.symm,warp,lane,_,le_rfl,short',a,off⟩
    · have loc : l = (S.prog.env u).meet mask m := by rw [← ord]; exact eq
      have before := past (P:=P u) hr' (l':=l') (o:=o') (ins:=ins') ⟨0,0,hit'⟩ gt loc hw
      exact False.elim (short'.ne (ih _ before u hu cu (warp.trans wt) rfl cut))

end Lachesis.SpeculativeTree.Meet
#print axioms Lachesis.SpeculativeTree.Meet.complete_prefix
