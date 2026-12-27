import Kernels.DeepSeekRouter.Schedule

/-! # A response before an unaccounted-for cut

Look only at the same warp. If an answer is performed, the operand of
each lane can be read at the corresponding meeting of its own walk. If
the meeting was refused the graph need not have any such answer, but it
still has every conflicting offer or the refusal has not started. -/

namespace Lachesis.Router.Meet
open Front Exec Warp
open AllReduce.Meet (advance through)

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
  {t u : S.Thread} {i m n k j : Nat} {site : Nat → Nat}
  {r : Record} {x : Offer} {ins : Offers}

def Through {allow : Record → Prop} (P : H.Prefix t allow) (n : Nat) : Prop :=
  (P.state P.cut).meets < n → P.Clear

def Begins {allow : Record → Prop} (P : H.Prefix t allow) (m : Nat) : Prop :=
  (P.state P.cut).meets = m → ∀ r, (H.runs t)[P.cut]? = some r → H.Seen t P.cut 0 →
    ∃ l x ins, First r l x ins

variable {l : Location} {o : Offer}

private theorem before_fail (hm : MeetR r.fail l o ins) : MeetR r l o ins := by
  obtain ⟨k,i,h⟩ := hm
  by_cases lt : k < r.own.length
  · exact ⟨k,i,by simpa only [StepOut.fail,List.getElem?_append_left lt] using h⟩
  · simp only [StepOut.fail,List.getElem?_append_right (Nat.le_of_not_lt lt)] at h
    cases e : k-r.own.length <;> cases i <;> simp [e] at h

private theorem bar_zero {e : Env Reg Location} {s z : Flow.State}
    (v : Valid e s r z) (hit : MeetR r l o ins)
    (h : e.code[o.site]? = some (none,.bar (.imm 0) (.imm 0) .sync)) : o.arg = 0 := by
  obtain ⟨_,_,line,st⟩ := stepFacts v
  obtain ⟨_,_,_,pos,arg,_⟩ := st.meet _ _ _ hit
  rw [pos,line] at h
  cases h
  exact (Option.some.inj (arg rfl)).symm

private theorem true_site {e : Env Reg Location} {s z : Flow.State}
    (h : Next e s r z) (hit : MeetR r l o ins) : s.pc = o.site ∧ Same e o.site o := by
  have yes {a b : Flow.State} {r : Record} (v : Valid e a r b) (hc : MeetR r l o ins) :
      a.pc = o.site ∧ Same e o.site o := by
    obtain ⟨_,_,_,st⟩ := stepFacts v
    exact ⟨(st.meet _ _ _ hc).2.2.2.1.symm,rfl,bar_zero v hc⟩
  rcases h with v|f
  · exact yes v hit
  cases f with
  | error => obtain ⟨_,hs,he⟩ := hit.mem; simp [StepOut.fail] at hs; subst_vars; simp at he
  | unset _ _ _ v _ => have hh := yes v (before_fail hit); exact hh

theorem number {allow : Record → Prop} {Q : H.Prefix u allow}
    (hm : ownAt H.runs u i k j = some (.meet ((S.prog.env t).meet full m) x ins))
    (hi : Q.cut ≤ i) : (Q.state Q.cut).meets ≤ m := by
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨w,tail⟩ := Q.suffix
  have at_b : ((H.runs u).drop Q.cut)[i-Q.cut]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le hi]; exact hr
  obtain ⟨_,_,pre,step,_⟩ := issues_at tail at_b
  obtain ⟨_,el,-⟩ := advance step (l := (S.prog.env t).meet full m) (o := x) (ins := ins) ⟨k,j,hx⟩
  exact (through pre).trans_eq (same_place el.symm).2.2

theorem match_step {allow : Record → Prop} {Q : H.Prefix u allow}
    (F : Frame H) (plan : Plan Q site n) (le : m ≤ n) (previous : Through Q m) (begins : Begins Q m)
    (hm : ownAt H.runs u i k j = some (.meet ((S.prog.env t).meet full m) x ins))
    (seen : ∃ e : H.E, ∃ s y, H.X.ev e = .own u (u,i) s y) :
    x.site = site m ∧ Sent Q m i x := by
  obtain ⟨e,s,y,he⟩ := seen
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp (id hm)
  rcases lt_or_ge i Q.cut with lt|ge
  · have eq := Option.some.inj (hr.symm.trans (Q.agree i lt))
    subst r
    have hit : MeetR (Q.recd i) ((S.prog.env t).meet full m) x ins := ⟨k,j,hx⟩
    have live := Q.running _ lt
    have step := Q.next _ live
    obtain ⟨_,loc,_⟩ := advance step hit
    have num := (same_place loc.symm).2.2
    obtain ⟨good,eq,pos⟩ := plan _ lt.le live (num.le.trans le) _ _ _ hit
    rw [num] at eq pos
    obtain ⟨pc,bar⟩ := true_site step hit
    exact ⟨pos,lt.le,live,num,pc,⟨ins,by rw [← eq]; exact hit⟩,bar⟩
  have bound := number (Q := Q) hm ge
  obtain ⟨r',hr',seen⟩ := Q.frontier F he ge
  have num : (Q.state Q.cut).meets = m := by
    apply bound.eq_or_lt.resolve_right
    intro less
    obtain ⟨eq,_⟩ := Q.behind (previous less) F he ge
    subst i
    obtain ⟨_,_,step⟩ := at_cut (P := Q) hr
    obtain ⟨_,loc,_⟩ := advance step (l := (S.prog.env t).meet full m) (o := x) (ins := ins) ⟨k,j,hx⟩
    exact less.ne (same_place loc.symm).2.2
  rcases ge.eq_or_lt with eq|gt
  · subst i
    obtain ⟨_,pos,answer,_⟩ := audit plan (bound.trans le) hr
      (l := (S.prog.env t).meet full m) (o := x) (ins := ins) ⟨k,j,hx⟩
    rw [num] at pos answer
    exact ⟨pos,answer⟩
  obtain ⟨_,_,_,first⟩ := begins num _ hr' seen
  exact ((after_cut (Q := Q) hr' first gt hm).ne num).elim


variable {allow : S.Thread → Record → Prop} (P : ∀ u, H.Prefix u (allow u))

/-- All earlier cuts of this warp are accounted for. A cut at m,
if any, has to be a meeting. -/
structure Ready (t : S.Thread) (site : Nat → Nat) (m : Nat) : Prop where
  plan : ∀ u, Peers (S := S) t u → Plan (P u) site m
  previous : ∀ u, Peers (S := S) t u → Through (P u) m
  begins : ∀ u, Peers (S := S) t u → Begins (P u) m

variable {P}

theorem Ready.resolve (ready : Ready P t site m) (F : Frame H)
    (num : ((P t).state (P t).cut).meets = m)
    (hr : (H.runs t)[(P t).cut]? = some r) (seen : H.Seen t (P t).cut 0)
    (first : First r l o ins) :
    l = (S.prog.env t).meet full m ∧ Sent (P t) m (P t).cut o ∧
    Reply (S.prog.env t) r l o ins := by
  obtain ⟨loc,pos,sent,z,v⟩ := audit (ready.plan _ (Peers.refl _)) num.le hr
    (l := l) (o := o) (ins := ins) ⟨0,0,first⟩
  refine ⟨by rwa [num] at loc,by rwa [num] at sent,reply H v first loc ?_⟩
  have at_ : ownAt H.runs t (P t).cut 0 0 = some (.meet l o ins) := by
    rw [ownAt,hr]; exact first
  rcases F.mode with all|no
  · right
    intro j x hx
    obtain ⟨u,i,k,a,y,hw,_⟩ := (H.issued.2.1 t _ _ _ l o ins at_ j x).mp hx
    rw [num] at loc pos
    subst l
    have ht := own_position hw
    obtain ⟨place,offer⟩ := match_step F (ready.plan _ ht) le_rfl (ready.previous _ ht)
      (ready.begins _ ht) hw (by obtain ⟨e,h⟩ := all u hw; exact ⟨e,_,_,h⟩)
    have h := offer.compatible
    unfold Same at h
    rw [ht.code,place,← pos,← sent.pc] at h
    exact ⟨by rw [place,← pos,← sent.pc],h.2⟩
  left
  rintro rfl
  exact no (P t) _ _ _ hr (seen trivial at_)

/-- What a returned reply knows about the operands of this meeting. -/
def Sources (P : ∀ u, H.Prefix u (allow u)) (t : S.Thread) (m : Nat) (ins : Offers) : Prop :=
  ∀ j : Fin 32, ∃ u i x, Peers (S := S) t u ∧ u.2.2.val % 32 = j.val ∧
    Sent (P u) m i x ∧ ins j = some x

theorem Ready.sources (ready : Ready P t site m) (F : Frame H) {e : H.E} {sem v}
    (ev : H.X.ev e = .own t (t,i) 1
      (.acc ⟨[(S.prog.env t).meet full m],.read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩))
    (ho : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m) o ins)) :
    Sources P t m ins := by
  intro j
  obtain ⟨u,a,b,sm,w,x,y,hu,hc,hw,hj,ha,hx,hit⟩ := H.at_lane ev ho j
  have ht : Peers (S := S) t u := ⟨hu,hc,hw⟩
  have sent := match_step F (ready.plan _ ht) le_rfl (ready.previous _ ht)
    (ready.begins _ ht) hx ⟨a,_,_,ha⟩
  exact ⟨u,b,x,ht,hj,sent.2,hit⟩

theorem Ready.clear (ready : Ready P t site m) (F : Frame H)
    (num : ((P t).state (P t).cut).meets = m)
    (ok : ∀ r, (H.runs t)[(P t).cut]? = some r → ∀ o ins,
      First r ((S.prog.env t).meet full m) o ins → Sent (P t) m (P t).cut o →
      Sources P t m ins → r.fails = false → allow t r) :
    (P t).Clear := by
  intro r hr seen
  obtain ⟨l,o,ins,first⟩ := ready.begins _ (Peers.refl _) num _ hr seen
  obtain ⟨rfl,sent,rep⟩ := ready.resolve F num hr seen first
  refine ⟨⟨o,ins,by rw [num]; exact ⟨first,rep⟩⟩,?_⟩
  intro done
  obtain ⟨sm,v,hv⟩ := rep.wait
  obtain ⟨e,he⟩ := done (z := .acc ⟨[(S.prog.env t).meet full m],
      .read sm (.wait (.reached ((S.prog.env t).peers full))) v⟩)
    (by rw [ownAt,hr,Option.bind_some,hv]; rfl)
  have src := ready.sources F (o := o) (ins := ins) he (by rw [ownAt,hr]; exact first)
  have pass := rep.pass (fun j => by
    obtain ⟨_,_,_,_,_,_,h⟩ := src j
    exact ⟨_,h⟩)
  refine (P t).short _ hr ⟨(P t).supplied_at hr seen,?_,ok _ hr o ins first sent src pass⟩
  rintro _ _ _ rfl
  contradiction

end Lachesis.Router.Meet
#print axioms Lachesis.Router.Meet.Ready.clear
