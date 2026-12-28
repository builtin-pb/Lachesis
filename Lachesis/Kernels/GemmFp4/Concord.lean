import Kernels.GemmFp4.Gate
import Kernels.GemmFp4.Fetch
import Kernels.GemmFp4.Broadcast

/-! # Agreement on all operands, including tensor memory addresses

The induction counts meetings. A lane contributing at count m cannot have
failed earlier, since the prefix up to that failure used at most m meetings.
Thus even when looking for the first failure we can compare both lanes'
calls on their symbolic paths. -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {issued : Thread ℓ → List (StepOut Loc)}

private theorem met_before (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (hi : (ℓ.prog text.program).Issued issued) {stop : Thread ℓ → Nat} {cap c w : Nat}
    (earlier : ∀ (t : Thread ℓ), c = t.1.val → w = t.2.val / 32 → ∀ (rs : List (StepOut Loc)), rs <+: issued t →
      rs.length ≤ stop t → ∀ x : Flow.Tape ((ℓ.prog text.program).env t) rs,
        (x.st rs.length).meets < cap → Answers 0 t (wins ℓ t) x)
    {t : Thread ℓ} {i k j μ m : Nat} {o : Offer} {ins : Offers}
    (met : ownAt issued t i k j = some (.meet (.meet c w μ m) o ins)) (lt : m < cap) (limit : i ≤ stop t) :
    c = t.1.val ∧ w = t.2.val / 32 ∧
    ∃ p, (beats (tape t (wins ℓ t)))[m]? = some p ∧ o.site = p.pc ∧
      ∀ u : Thread ℓ, t.1.val = u.1.val → t.2.val / 32 = u.2.val / 32 →
        o.arg = (argOf ((ℓ.prog text.program).env u) ((ℓ.prog text.program).env u).start
          (callAt u p (fun _ => 0))).getD 0 := by
  obtain ⟨r,row,ev⟩ := Option.bind_eq_some_iff.mp met
  obtain ⟨z,all⟩ := hi.1 t
  obtain ⟨_,_,_,_,id⟩ := (later_meets all).2 _ o ins (meetIn_of_ownAt met)
  obtain ⟨ct,wp,_,_⟩ := Loc.meet.inj id
  specialize earlier t ct wp
  obtain ⟨pre,tail,s,eq,run,past,_⟩ := all.split
  obtain ⟨x,st⟩ := Flow.of_run run
  have sub : pre <+: issued t := ⟨tail,eq.symm⟩
  rw [eq] at row
  have before : i < pre.length := by
    refine Nat.lt_of_not_le fun ge => ?_
    rw [List.getElem?_append_right ge] at row
    have halt := (past.resolve_left (by rintro rfl; simp at row)).halt
    obtain ⟨v,one,two⟩ := RunBy.split (eq ▸ all)
    obtain ⟨_,_,le,_,same⟩ := (later_meets two).2 _ o ins (meetIn_of_mem (List.mem_of_getElem? row) ⟨k,j,ev⟩)
    have small : (x.st pre.length).meets < cap := by
      rw [st,← meets_eq one run.issues rfl]
      exact le.trans_lt ((Loc.meet.inj same).2.2.2 ▸ lt)
    exact (thread_checked h a t _ x (earlier pre sub (ge.trans limit) x small)).2 (st.symm ▸ halt)
  rw [List.getElem?_append_left before] at row
  have v := x.step row
  have mr : MeetR r (.meet c w μ m) o ins := ⟨k,j,ev⟩
  obtain ⟨_,_,same⟩ := (next_meets (.inl v)).2 _ _ _ mr
  obtain ⟨cta,warp,_,count⟩ := Loc.meet.inj same
  refine ⟨cta,warp,?_⟩
  obtain ⟨y,sy⟩ := Flow.of_run (x.prior before.le)
  rw [count,← sy] at lt ⊢
  rw [← sy] at v
  exact seat h a (earlier _ ((List.take_prefix i pre).trans sub) (by rw [List.length_take]; exact (Nat.min_le_left _ _).trans limit) y lt) v mr

/-- The shared load of the tensor memory handle, in the two roles that use it. -/
def Handles (ℓ : KLaunch) (issued : Thread ℓ → List (StepOut Loc)) (stop : Thread ℓ → Nat) : Prop :=
  ∀ (t : Thread ℓ) (rs : List (StepOut Loc)), rs <+: issued t → rs.length ≤ stop t →
  ∀ (x : Flow.Tape ((ℓ.prog text.program).env t) rs) n, 23 ≤ n → n ≤ rs.length →
    ∀ c, (tape t (wins ℓ t))[n]? = some c →
    (∀ m < n, ∀ b, (tape t (wins ℓ t))[m]? = some b → b.Good x m) →
    c.At ((ℓ.prog text.program).env t) (x.st n) → Handle t rs n c

/-- No meeting in the prefix is barrier 2. -/
def Early (t : Thread ℓ) (count : Nat) : Prop :=
  ∀ m < count, ∀ p, (beats (tape t (wins ℓ t)))[m]? = some p → p.pc ≠ 366 ∧ p.pc ≠ 647

theorem Early.away {t : Thread ℓ} {rs : List (StepOut Loc)} {m : Nat} {c : Slot} {r : StepOut Loc}
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (early : Early t (x.st rs.length).meets)
    (le : m+1 ≤ rs.length) (before : (tape t (wins ℓ t))[m]? = some c)
    (first : ∀ j < m, ∀ c, (tape t (wins ℓ t))[j]? = some c → c.Good x j)
    (v : Valid ((ℓ.prog text.program).env t) (x.st m) r (x.st (m+1)))
    (inc : (x.st (m+1)).meets = (x.st m).meets + 1) :
    (x.st m).pc ≠ 366 ∧ (x.st m).pc ≠ 647 := by
  have path := follows h a t (wins ℓ t) x
  have here := path.1 m _ before (by simpa only [Nat.zero_add] using first)
  rw [Nat.zero_add] at here
  have lt := (List.getElem?_eq_some_iff.mp before).choose
  have yes := slot_meets here v
  rw [inc,Nat.add_left_cancel_iff] at yes
  have one := beat_at before (by simpa using yes.symm)
  rw [← beats_count path (by omega) first] at one
  have small : (x.st m).meets < (x.st rs.length).meets := by
    have next := (x.prior le).issues
    have all := x.last_run.issues
    conv at all => arg 3; rw [← List.take_append_drop (m+1) rs]
    obtain ⟨_,left,right⟩ := RunBy.split all
    have eq := meets_eq left next rfl
    exact Nat.lt_of_lt_of_le (by rw [eq,inc]; omega) (later_meets right).1
  have excl := early _ small _ one
  rw [← show (x.st m).pc = c.spot.pc from here.1] at excl
  exact excl

private theorem no_load {t : Thread ℓ} {rs : List (StepOut Loc)} {n : Nat} {c : Slot}
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (early : Early t (x.st rs.length).meets)
    (start : 23 ≤ n) (le : n ≤ rs.length) (hit : (tape t (wins ℓ t))[n]? = some c)
    (prev : ∀ m < n, ∀ b, (tape t (wins ℓ t))[m]? = some b → b.Good x m)
    (at_ : c.At ((ℓ.prog text.program).env t) (x.st n)) : Handle t rs n c := by
  intro pc
  exfalso
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have good {m : Nat} (small : m < n) := prev m small _ (List.getElem?_eq_getElem (show m < (tape t (wins ℓ t)).length by omega))
  obtain ⟨m,small,r,row,where_,took⟩ := preceding x n le (fun j small r row => by
    obtain ⟨r',row',_,ok,_⟩ := good small
    exact Option.some.inj (row'.symm.trans row) ▸ ok) (pc.imp at_.1.trans fun e => by rw [at_.1.trans e]; decide)
  have inc : (x.st (m+1)).meets = (x.st m).meets + 1 := by
    obtain ⟨told,pick,step⟩ := took
    exact (instr_facts (g := none) rfl step).meets
  have excl := Early.away h a early (by omega) (List.getElem?_eq_getElem (by omega)) (fun j less => prev j (less.trans small)) (x.step row) inc
  exact where_.elim excl.1 excl.2

theorem answers (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (hi : (ℓ.prog text.program).Issued issued)
    {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted)
    (t : Thread ℓ) (rs : List (StepOut Loc)) (sub : rs <+: issued t) (le : rs.length ≤ stop t)
    (x : Flow.Tape ((ℓ.prog text.program).env t) rs)
    (known : Handles ℓ issued stop ∨ Early t (x.st rs.length).meets) : Answers 0 t (wins ℓ t) x := by
  generalize he : (x.st rs.length).meets = cap at known
  induction cap using Nat.strong_induction_on generalizing t rs with
  | _ cap ih =>
    have prior := @met_before ℓ issued h a hi stop cap t.1.val (t.2.val / 32) (by
      intro u ct wp ps sub done y small
      apply ih _ small u ps sub done y
      · rfl
      · refine known.imp_right fun early m lt p hit => early m (lt.trans small) p ?_
        rwa [beats_eq (win' := wins ℓ u) ct wp])
    have all : ∀ i < rs.length, ∀ k j l o ins, ownAt issued t i k j = some (.meet l o ins) →
        ∀ q y, ins q = some y → o = y := by
      intro i lt k j l o ins met q y seen
      obtain ⟨u,i',k',j',ins',other,_⟩ := (hi.2.1 t i k j l o ins met q y).1 seen
      obtain ⟨r,row,ev⟩ := Option.bind_eq_some_iff.mp met
      obtain ⟨tail,eq⟩ := sub
      rw [← eq, List.getElem?_append_left lt] at row
      obtain ⟨μ,m,_,small,rfl⟩ := (later_meets x.last_run.issues).2 _ o ins
        (meetIn_of_mem (List.mem_of_getElem? row) ⟨k,j,ev⟩)
      rw [he] at small
      obtain ⟨_,_,p,hp,sp,ap⟩ := prior met small (lt.le.trans le)
      obtain ⟨cta,warp,b,hb,sb,ab⟩ := prior other small (hx.came rfl hi ad (lt.trans_le le) met other)
      rw [beats_eq (win' := wins ℓ u) cta warp] at hp
      obtain rfl := Option.some.inj (hp.symm.trans hb)
      have s := sp.trans sb.symm
      have g := (ap u cta warp).trans (ab u rfl rfl).symm
      cases o; cases y; exact congrArg₂ Offer.mk s g
    have agree : Agreed issued t rs.length := by
      intro i lt k j l o ins met q y seen
      rw [all i lt k j l o ins met q y seen]
      exact ⟨rfl,rfl⟩
    apply after_inputs a h sub (fun lt read v => param_return rfl a hi.1 hx.events ad read v
      (fun _ _ _ _ _ _ _ _ _ _ hit => hx.done (lt.trans_le le) hit))
    apply after_exchange h a hi hx ad sub le agree
    rcases known with handles|early
    · exact handles t rs sub le x
    · rw [← he] at early
      exact fun _ start le _ hit prev at_ => no_load h a early start le hit prev at_

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.answers
