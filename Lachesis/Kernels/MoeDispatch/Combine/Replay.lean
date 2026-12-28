import Kernels.MoeDispatch.Combine.Touch
import Kernels.MoeDispatch.Combine.Input
import Kernels.MoeDispatch.Combine.Shape

/-! # Reach the row barrier before asking about shared replies

For any choice of the map, make the preferred continuation read that
map and its corresponding compacted rows. The global map agreement
suffices to pass every meeting, since the first selected shared load
is after all of them. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {route : Router}
    {ok : Record → Prop} {P : H.Prefix t ok} {a : Routes} {l : List Location} {v : Val}

def forThread (route : Router) (t : S.Thread) :=
  route (t.1.val/48) (t.1.val%8) t.2.1.val

def permit (route : Router) (C : Calls) (t : S.Thread) :=
  allow (S:=S) t C (forThread (S:=S) route t)

structure Replay (H : History S C) (route : Router) where
  view : ∀ t : S.Thread, H.Prefix t (permit (S:=S) route C t)
  path : ∀ t : S.Thread, t.1.val/8%6 = 5 → Plan (view t) (forThread (S:=S) route t)
  answers : Answers H route

noncomputable def Answers.replay (a : Answers H route)
    (view : ∀ t : S.Thread, H.Prefix t (permit (S:=S) route C t) :=
      fun t => Classical.choice (H.of_issued t _)) : Replay H route where
  view := view
  path t hc := Classical.choice (plan _ (input H (a.valid _ (H.contract.bound t.1) _
    (Nat.mod_lt _ (by decide)) t.2.1.val)) hc)
  answers := a

theorem Plan.within {r} (p : Plan P a) (hr : (H.runs t)[P.cut]? = some r) :
    P.cut < endStep (S:=S) t C a := by
  apply p.last.lt_of_ne
  intro eq
  obtain ⟨z,hz⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1] at hz
  obtain ⟨_,step,_⟩ := hz
  have ex : Exited (S.prog.env t) (P.state P.cut) := by
    rw [eq,Exited,p.back.here.pc,List.getElem?_eq_none le_rfl]
  rcases step with vv|ff
  · rw [Valid,show (S.prog.env t).code[_]? = none from ex] at vv
    exact vv
  exact ff.noStep.1 ex

private theorem not_read {v' i r}
    (s : Sharing (S:=S) t C a v' i r) (eq : r = oneRead l v) : False := by
  cases s <;> cases eq

theorem Plan.shared_after (p : Plan P a) (hc : t.1.val/8%6 = 5)
    (hr : (H.runs t)[P.cut]? = some (oneRead l v)) (hl : Share l) :
    active (S:=S) t C ∧ rowsStep (S:=S) t a < P.cut ∧
      rowMeet t.2.2.val < (P.state P.cut).meets := by
  obtain ⟨w,hw⟩ := read_shape hc hr
  obtain ⟨hn,kind⟩ := p.touch (p.within hr) (by rw [hw]; exact Touch.one hl)
  have lt := kind.resolve_left (fun s => not_read s hw)
  refine ⟨hn,lt,?_⟩
  have mts := Meet.bound (P:=P) (fun i _ hi => P.running _ hi)
    (show rowsStep (S:=S) t a+1 ≤ P.cut from lt)
  rw [(p.middle hn).here.mt] at mts
  exact mts

theorem sharing {name : String} {o n : Nat} (h : 0 < n) :
    Share (sharedBytes t.1.val t.2.1.val name o n) :=
  ⟨t.1.val,name,t.2.1.val,o,List.mem_map.mpr ⟨0,List.mem_range.mpr h,rfl⟩⟩

namespace Replay
variable (R : Replay H route)

theorem agrees_by (t : S.Thread) (hc : t.1.val/8%6 = 5)
    (shared : ∀ {l v e z}, (H.runs t)[(R.view t).cut]? = some (oneRead l v) →
      H.X.ev e = .own t (t,(R.view t).cut) 0 (.acc ⟨l,.read .weak .ret v⟩) →
      Expected (S:=S) t C (forThread (S:=S) route t) l z → Share l → v = .num z) :
    (R.view t).Agrees := by
  intro l v hr e he l' w x expected eq
  simp only [oneRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Lachesis.Access.mk.injEq,Op.read.injEq,true_and,and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have size := (H.combine_dims t hc).1
  have ne : At.indices C.capacity ≠ At.ranks := by
    have lim := H.contract.valid.step (t.1.val/48) (H.contract.bound t.1)
    unfold At.indices At.align At.ranks; omega
  cases expected with
  | index hn lane =>
    simpa [forThread,ne] using R.answers.map hc (by omega) lane (.inr rfl) he
  | rank hn live =>
    simpa [forThread] using R.answers.map hc (by omega) (Routes.live_lane live) (.inl rfl) he
  | count => exact shared hr he .count (sharing (t:=t) (by decide))
  | ptr k hk => exact shared hr he (.ptr k hk) (sharing (t:=t) (by decide))

theorem agrees_until (t : S.Thread) (hc : t.1.val/8%6 = 5)
    (early : ((R.view t).state (R.view t).cut).meets ≤ rowMeet t.2.2.val) : (R.view t).Agrees := by
  apply R.agrees_by t hc
  intro l v e z hr he expected hl
  exact ((Nat.not_lt_of_ge early) ((R.path t hc).shared_after hc hr hl).2.2).elim

/-- Each observed instruction either belongs to the prefix or finds it
already past the row barrier. -/
def Through : Prop :=
  ∀ {t : S.Thread}, t.1.val/8%6 = 5 →
    ∀ {i k x e}, H.X.ev e = .own t (t,i) k x →
      i < (R.view t).cut ∨ active (S:=S) t C ∧
        rowsStep (S:=S) t (forThread (S:=S) route t) < (R.view t).cut

theorem passed (t : S.Thread) (hc : t.1.val/8%6 = 5)
    (h : rowMeet t.2.2.val < ((R.view t).state (R.view t).cut).meets) :
    active (S:=S) t C ∧ rowsStep (S:=S) t (forThread (S:=S) route t) < (R.view t).cut := by
  let p := R.path t hc
  have path := p.front.join p.back
  have bound (k : Nat) (le : (R.view t).cut ≤ k)
      (hi : k ≤ endStep (S:=S) t C (forThread (S:=S) route t)) :=
    Meet.bound (P:=R.view t) (fun i _ h => (path.path.at_step (Nat.zero_le i) (h.trans_le hi)).1) le
  have hn : active (S:=S) t C := by
    by_contra bad
    have high := bound _ p.last le_rfl
    rw [path.here.mt,meetings,ite_eq_right bad] at high
    unfold rowMeet at h
    split at h <;> omega
  refine ⟨hn,?_⟩
  by_contra! le
  obtain ⟨lt,bar⟩ := p.rows hn
  have high := bound _ le lt.le
  have slot : Meet.Slot sites (R.view t) (rowMeet t.2.2.val)
      (rowsStep (S:=S) t (forThread (S:=S) route t)) := by
    refine Meet.barrier_slot bar ?_
    by_cases hw : t.2.2.val/32 = 1 <;> simp [sites,rowMeet,hw]
  rw [slot.number (path.path.at_step (Nat.zero_le _) lt).1] at high
  exact h.not_ge high

theorem through_all (present : ∀ t, H.Present t) : R.Through := by
  intro t hc i k x e he
  by_cases past : rowMeet t.2.2.val < ((R.view t).state (R.view t).cut).meets
  · exact .inr (R.passed t hc past)
  let cap := fun m => m ≤ rowMeet t.2.2.val
  have done : (R.view t).cut = (H.runs t).length := by
    apply Meet.local_full (sites:=sites) (cap:=cap) R.view present (fun _ => checks.guard)
      t.1.val (t.2.2.val/32) (fun _ _ le h => le.trans h) _ _ _ t rfl rfl rfl (Nat.le_of_not_lt past)
    · intro u hu _
      exact fun i live le _ => (R.path u (by rw [hu,hc])).scheduled (by rw [hu,hc]) i live le trivial
    intro u hu hw le
    apply R.agrees_until u (by rw [hu,hc])
    unfold cap rowMeet at le
    unfold rowMeet
    split_ifs at * <;> omega
  obtain ⟨n,j,key,at_⟩ := H.own he
  obtain rfl : i = n := (Prod.mk.inj key).2
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp at_
  exact .inl (done.symm ▸ (List.getElem?_eq_some_iff.mp hr).1)

theorem through_accept (accept : ∀ t : S.Thread, (R.view t).Accepts) : R.Through := by
  intro t hc i k x e he
  by_cases past : rowMeet t.2.2.val < ((R.view t).state (R.view t).cut).meets
  · exact .inr (R.passed t hc past)
  have al := (R.view t).aligned checks.guard (accept t) (R.agrees_until t hc (Nat.le_of_not_lt past))
  exact .inl (al.seen he)

end Replay
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.through_all
