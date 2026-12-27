import Kernels.AllReduce.Meet.Accept

/-! # No first refusal

Choose a refusal with the least meeting number across all threads. An offer at this meeting must be from a peer still following its path or at the peer's own boundary. A peer already beyond its boundary would have refused a strictly earlier meeting. -/

namespace Lachesis.AllReduce.Meet
open Front Warp

variable {S : Launches} {C : Calls} {H : History S C} (P : ∀ t, H.Prefix t)
    (present : ∀ t, H.Present t) (plans : ∀ t, Ordered (P t))

include present plans

private theorem none_short (m : Nat) (t : S.Thread) (num : ((P t).state (P t).cut).meets = m) :
    ¬(P t).cut < (H.runs t).length := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    intro short
    obtain ⟨l,o,ins,hr⟩ := (P t).first_refusal (present t) short
    obtain ⟨hn,hl,exp,z,v⟩ := boundary (plans t) hr
    rw [num] at hl exp
    apply no_refusal H hn v exp
    intro i x hx
    have at_ : ownAt H.runs t (P t).cut 0 0 = some (.meet l o ins) := by rw [ownAt,hr]; rfl
    obtain ⟨u,b,k,j,ys,hw,-⟩ := (H.issued.2.1 t _ _ _ l o ins at_ i x).mp hx
    obtain ⟨r,hb,hx'⟩ := Option.bind_eq_some_iff.mp hw
    have peer {n} (eq : l = (S.prog.env u).meet full n) :
        u.2.2.val/32 = t.2.2.val/32 ∧ n = m := by
      have h := eq.symm.trans hl
      simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at h
      tauto
    rcases lt_trichotomy b (P u).cut with lt|eq|gt
    · have he := Option.some.inj (hb.symm.trans ((P u).agree b lt))
      have meet : MeetR ((P u).recd b) l x ys := ⟨k,j,by rw [← he]; exact hx'⟩
      obtain ⟨-,-,n,eq,pe⟩ := plans u b ((P u).running _ lt) lt.le _ _ _ meet
      obtain ⟨warp,rfl⟩ := peer eq
      rwa [warp] at pe
    · subst b
      obtain ⟨l',o',ins',hr'⟩ := (P u).first_refusal (present u)
        (List.getElem?_eq_some_iff.mp hb).1
      have meet : MeetR (refused l' o' ins') l x ys :=
        ⟨k,j,by rw [← Option.some.inj (hb.symm.trans hr')]; exact hx'⟩
      obtain ⟨st,hst,ev⟩ := meet.mem
      simp [refused] at hst
      rcases hst with rfl|rfl
      · obtain ⟨rfl,rfl,rfl⟩ := Ev.meet.inj (List.mem_singleton.mp ev)
        obtain ⟨-,eq,pe,-⟩ := boundary (plans u) hr'
        obtain ⟨warp,rfl⟩ := peer eq
        rwa [warp] at pe
      · simp at ev
    · have short' := gt.trans (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨l',o',ins',hr'⟩ := (P u).first_refusal (present u) short'
      obtain ⟨w,endw⟩ := (P u).suffix
      have hget : ((H.runs u).drop (P u).cut)[b-(P u).cut]? = some r := by
        rw [List.getElem?_drop,Nat.add_sub_of_le gt.le]; exact hb
      obtain ⟨a,d,-,step,-⟩ := issues_at endw hget
      obtain ⟨mask,eq,-⟩ := advance step (l := l) (o := x) (ins := ys) ⟨k,j,hx'⟩
      have ord := eq.symm.trans hl
      simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at ord
      have loc : l = (S.prog.env u).meet mask m := by rwa [show m = a.meets by omega]
      exact (ih _ (past (P u) hr' gt loc hw) u rfl short').elim

theorem aligned (t : S.Thread) : (P t).Aligned := by
  intro _ _ _ h
  exact (none_short P present plans _ t rfl (List.getElem?_eq_some_iff.mp h).1).elim

end Lachesis.AllReduce.Meet
#print axioms Lachesis.AllReduce.Meet.aligned
