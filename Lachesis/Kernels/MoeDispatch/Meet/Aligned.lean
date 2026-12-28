import Kernels.MoeDispatch.Meet.Schedule

/-! # A least refused meeting would have only compatible offers

Work within one launch and one warp. Even if some peer issued an offer
after its own refusal, that peer would have refused a strictly earlier
meeting. This uses the model's count of issued meetings, including those
that failed. -/

namespace Lachesis.Dispatch.Meet
open Front Warp
open AllReduce.Meet (advance)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : S.Thread → Record → Prop}
    {sites : Sites} {cap : Nat → Prop}

theorem first_refusal {allow : Record → Prop} {P : H.Prefix t allow}
    (present : H.Present t) (check : Checks (fun r => Router.PairSupplied (S:=S) t.1 r → allow r)) (good : P.Agrees)
    (lt : P.cut < (H.runs t).length) :
    ∃ l o ins, (H.runs t)[P.cut]? = some (refused l o ins) := by
  have hr := List.getElem?_eq_getElem lt
  have bad := P.short _ hr
  have both := P.pairs hr fun _ _ _ h => present h
  rcases History.Prefix.classify check bad both with ⟨l,o,ins,eq⟩|⟨l,v,eq⟩
  · exact ⟨l,o,ins,hr.trans (congrArg some eq)⟩
  have hx := hr.trans (congrArg some eq)
  obtain ⟨a,he⟩ := present (i := P.cut) (k := 0) (j := 0)
    (x := .acc ⟨l,.read .weak .ret v⟩) (by rw [ownAt,hx]; rfl)
  rw [eq] at bad
  refine (bad ⟨?_,by simp [oneRead,refused],good l v hx a he⟩).elim
  intro idx p o n w hp _ h
  simp only [oneRead,argumentRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.read.injEq,and_true,true_and] at h
  obtain ⟨rfl,rfl⟩ := h
  exact H.param_load hp he

variable (P : ∀ t, H.Prefix t (allow t))
    (present : ∀ t, H.Present t)
    (checked : ∀ t : S.Thread, Checks (fun r => Router.PairSupplied (S:=S) t.1 r → allow t r))
    (agrees : ∀ t, (P t).Agrees)

private theorem num_eq {u : S.Thread} {mask mask' a b : Nat}
    (h : (S.prog.env u).meet mask a = (S.prog.env t).meet mask' b) :
    u.1.val = t.1.val ∧ u.2.2.val/32 = t.2.2.val/32 ∧ a = b := by
  simp only [History.meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at h
  tauto

private theorem same {u : S.Thread} {o : Offer} {m}
    (h : (S.prog.env u).meet full m = (S.prog.env t).meet full m)
    (p : Compatible (S := S) u (sites u.1.val (u.2.2.val/32) m) o)
    (H : History S C) :
    Compatible (S := S) t (sites t.1.val (t.2.2.val/32) m) o := by
  obtain ⟨hk,hw,_⟩ := num_eq h
  rw [hk,hw] at p
  refine ⟨p.1,fun hb => p.2 ?_⟩
  simp only [IsBar,H.code,show u.1 = t.1 from Fin.ext hk] at hb ⊢
  exact hb

include present checked in
theorem local_full (launch warp : Nat) (down : ∀ i j, i ≤ j → cap j → cap i)
    (plans : ∀ t : S.Thread, t.1.val = launch → t.2.2.val/32 = warp → Scheduled sites cap (P t))
    (ok : ∀ t : S.Thread, t.1.val = launch → t.2.2.val/32 = warp →
      cap ((P t).state (P t).cut).meets → (P t).Agrees)
    (m : Nat) (t : S.Thread) (ht : t.1.val = launch) (wt : t.2.2.val/32 = warp)
    (num : ((P t).state (P t).cut).meets = m) (hc : cap m) :
    (P t).cut = (H.runs t).length := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    apply (P t).le.eq_or_lt.resolve_right
    intro short
    obtain ⟨l,o,ins,hr⟩ := first_refusal (P := P t) (present t) (checked t) (ok t ht wt (num.symm ▸ hc)) short
    obtain ⟨hl,exp,z,v⟩ := boundary (plans t ht wt) (num.symm ▸ hc) hr
    rw [num] at hl exp
    apply no_refusal H v exp
    intro i x hx
    have at_ : ownAt H.runs t (P t).cut 0 0 = some (.meet l o ins) := by rw [ownAt,hr]; rfl
    obtain ⟨u,b,k,j,ys,hw,-⟩ := (H.issued.2.1 t _ _ _ l o ins at_ i x).mp hx
    obtain ⟨r,hb,hx'⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨_,hz⟩ := H.issued.1 u
    obtain ⟨s,d,_,step,_⟩ := issues_at hz hb
    obtain ⟨mask,eq,_⟩ := advance step (l := l) (o := x) (ins := ys) ⟨k,j,hx'⟩
    obtain ⟨id,wd,ord⟩ := num_eq (eq.symm.trans hl)
    have hu := id.trans ht
    have wu := wd.trans wt
    rcases lt_or_ge b (P u).cut with lt|ge
    · have he := Option.some.inj (hb.symm.trans ((P u).agree b lt))
      have meet : MeetR ((P u).recd b) l x ys := ⟨k,j,by rw [← he]; exact hx'⟩
      obtain ⟨mask',eq',_⟩ := advance ((P u).next b ((P u).running b lt)) meet
      have ord' := (num_eq (eq'.symm.trans hl)).2.2
      obtain ⟨-,n,loc,pe⟩ := plans u hu wu b ((P u).running b lt) lt.le (ord'.symm ▸ hc) _ _ _ meet
      obtain rfl := (num_eq (loc.symm.trans hl)).2.2
      exact same (loc.symm.trans hl) pe H
    obtain ⟨w,tail⟩ := (P u).suffix
    have at_b : ((H.runs u).drop (P u).cut)[b-(P u).cut]? = some r := by
      rw [List.getElem?_drop,Nat.add_sub_of_le ge]; exact hb
    obtain ⟨_,_,pre,step',_⟩ := issues_at tail at_b
    obtain ⟨_,el,-⟩ := advance step' (l := l) (o := x) (ins := ys) ⟨k,j,hx'⟩
    have le := (AllReduce.Meet.through pre).trans_eq (num_eq (el.symm.trans hl)).2.2
    have cut := down _ _ le hc
    have short' := ge.trans_lt (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨l',o',ins',hr'⟩ := first_refusal (P := P u) (present u) (checked u)
      (ok u hu wu cut) short'
    rcases ge.eq_or_lt with eqcut|gt
    · subst b
      have hit : MeetR (refused l' o' ins') l x ys :=
        ⟨k,j,by rw [← Option.some.inj (hb.symm.trans hr')]; exact hx'⟩
      obtain ⟨st,hst,ev⟩ := hit.mem
      simp [refused] at hst
      rcases hst with rfl|rfl
      · obtain ⟨rfl,rfl,rfl⟩ := Ev.meet.inj (List.mem_singleton.mp ev)
        obtain ⟨loc,pe,-⟩ := boundary (plans u hu wu) cut hr'
        have ord' := (num_eq (loc.symm.trans hl)).2.2
        rw [ord'] at loc pe
        exact same (loc.symm.trans hl) pe H
      · simp at ev
    · have loc : l = (S.prog.env u).meet mask m := by rw [← ord]; exact eq
      have before := past (P u) hr' gt loc hw
      exact False.elim (short'.ne (ih _ before u hu wu rfl cut))

include present checked agrees in
theorem full (launch : Nat) (down : ∀ i j, i ≤ j → cap j → cap i)
    (plans : ∀ t : S.Thread, t.1.val = launch → Scheduled sites cap (P t))
    (m : Nat) (t : S.Thread) (ht : t.1.val = launch)
    (num : ((P t).state (P t).cut).meets = m) (hc : cap m) :
    (P t).cut = (H.runs t).length := by
  exact local_full P present checked launch (t.2.2.val/32) down
    (fun u hu _ => plans u hu) (fun u _ _ _ => agrees u) m t ht rfl num hc

end Lachesis.Dispatch.Meet
#print axioms Lachesis.Dispatch.Meet.full
