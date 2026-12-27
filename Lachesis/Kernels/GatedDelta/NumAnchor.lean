import Kernels.GatedDelta.CrossUses
import Kernels.GatedDelta.ProtocolInjective

/-! # The waits of a thread tell where it is

No thread waits twice for one phase of one word. So the item that waits stands at the cue that says so, and what the
thread does between two waits stands between their cues. -/

namespace Lachesis.GatedDelta.Protocol
open Front
variable {k : KLaunch} {c m : Nat} {x : MbWord} {s t : Place k c}

private theorem turnsBack (w lane : Nat) (elect : Bool) (n : Nat) : ∀ t ∈ body w lane elect n, t.seat = none → t.channel = .state → t.back = true → t.u = if w < 8 then 0 else 1 := by
  unfold body
  split_ifs <;> intro t ht <;> first | omega | skip
  all_goals
    simp only [List.mem_append,List.mem_flatMap,List.mem_range,inverse,init,state,finish,first,load,fill,second,fetch,store,wait,post] at ht
    intro h1 h2 h3
    obtain ⟨r,j,y,b,u,q⟩ := t
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    simp only [Tick.mk.injEq,List.mem_cons,List.not_mem_nil,List.mem_append,reduceCtorEq,and_false,false_and,or_false,false_or,and_true,true_and,exists_false] at ht
    first | exact ht.elim | skip
    try split_ifs at ht
    all_goals first | omega | simp_all

/-- The phases that a wait can be for, in order: `W` counts them up to a task. -/
private theorem waits_at {p : Place k c} (h : p.op = .wait x m) (i u : Nat) (e : i = p.i) (hu : u = if x.channel = .state ∧ x.back = true ∧ 8 ≤ p.w then 1 else 0) :
    (x.channel = .state → p.tick.u ≤ 1 ∧ (i < tasks k c → p.tick.u = u ∧ p.tick.j + u ≤ chunks k c i) ∧ (¬i < tasks k c → p.tick.u = 0 ∧ p.tick.j = 0)) ∧
    (x.channel ≠ .state → p.tick.u < turns x.channel ∧ (i < tasks k c → p.tick.j < chunks k c i)) := by
  subst e hu
  obtain ⟨no,ch,bk,-⟩ := p.waiting h
  rcases p.mem with ⟨hi,hb⟩ | ⟨hi,hd⟩
  · have T := ((body_span (w := p.w) p.lt p.elect (chunkPairs k c p.i)).every _ hb).2.2.1
    have R := body_recognized _ _ _ _ _ hb no
    obtain ⟨t1,t2,t3,-⟩ := T
    refine ⟨fun st => ?_,fun st => ⟨?_,fun _ => ?_⟩⟩
    · have U := turnsBack _ _ _ _ _ hb no (ch.trans st)
      refine ⟨by omega,fun _ => ?_,fun h => (h hi).elim⟩
      rw [bk] at U t3 R
      cases b : x.back with
      | false =>
        have := (R (.inr b)).2
        rw [ch,st] at this
        change p.tick.u < 1 at this
        simp only [st,Bool.false_eq_true,false_and,and_false,ite_false]
        omega
      | true =>
        have U := U b
        rw [b] at t3
        simp only [ite_true] at t3
        have t3 := t3 (ch.trans st)
        by_cases w8 : p.w < 8
        · rw [ite_eq_left w8] at U
          have := t3 U no
          simp only [st,true_and,show ¬8 ≤ p.w by omega,ite_false]
          omega
        · rw [ite_eq_right w8] at U
          simp only [st,true_and,show 8 ≤ p.w by omega,ite_true]
          omega
    · have := (R (.inl (by rw [ch]; exact st))).2
      rwa [ch] at this
    · rcases t1 with h | h
      · exact h
      · exact (st (ch.symm.trans h.1)).elim
  · obtain ⟨-,-,dj,du,-⟩ := drain_wait hd
    refine ⟨fun st => ⟨by omega,fun h => by omega,fun _ => ⟨du,?_⟩⟩,fun st => ⟨?_,fun h => by omega⟩⟩
    · rw [ch,st] at dj; change _ < 1 at dj; omega
    · rw [du]; cases x.channel <;> decide

theorem sameWait (hs : s.op = .wait x m) (ht : t.op = .wait x m) (hw : s.w = t.w) (hl : s.lane = t.lane) (he : s.elect = t.elect) : s = t := by
  obtain ⟨sn,sc,sb,sm⟩ := s.waiting hs
  obtain ⟨tn,tc,tb,tm⟩ := t.waiting ht
  have word {p : Place k c} (h : p.op = .wait x m) : (prior k c p.i + p.tick.j) % x.channel.depth = x.stage := by
    obtain ⟨n,ch,-⟩ := p.waiting h
    simp only [Place.op,Tick.op,n,Channel.take,MbOp.wait.injEq] at h
    rw [← ch]; exact congrArg MbWord.stage h.1
  have sw := word hs
  have tw := word ht
  have A := waits_at hs _ _ rfl rfl
  have B := waits_at ht _ _ rfl rfl
  rw [← hw] at B
  generalize (if x.channel = .state ∧ x.back = true ∧ 8 ≤ s.w then 1 else 0 : Nat) = u at A B
  rw [sc,sb] at sm
  rw [tc,tb] at tm
  have step {a b : Nat} (h : a < b) : prior k c a + chunks k c a ≤ prior k c b := orderedPrior k c (show a+1 ≤ b from h)
  have top {p : Place k c} : p.i ≤ tasks k c := by rcases p.mem with h | h <;> omega
  have ts := top (p := s)
  have tt := top (p := t)
  have key : s.i = t.i ∧ s.tick.j = t.tick.j ∧ s.tick.u = t.tick.u := by
    by_cases st : x.channel = .state
    · replace A := A.1 st
      replace B := B.1 st
      rw [st] at sm tm
      simp only [Channel.turn] at sm tm
      rcases lt_trichotomy s.i t.i with h | h | h
      · have := step h; omega
      · rw [h] at A sm; by_cases l : t.i < tasks k c <;> simp only [l,true_implies,not_true_eq_false,not_false_eq_true,false_implies,true_and,and_true] at A B <;> omega
      · have := step h; omega
    · replace A := A.2 st
      replace B := B.2 st
      obtain ⟨n,v⟩ : prior k c s.i + s.tick.j = prior k c t.i + t.tick.j ∧ s.tick.u = t.tick.u := by
        generalize prior k c s.i + s.tick.j = a at *
        generalize prior k c t.i + t.tick.j = b at *
        have a1 := A.1
        have b1 := B.1
        have e := sm.trans tm.symm
        rw [← tw] at sw
        cases h : x.channel <;> rw [h] at a1 b1 e sw st <;> simp [Channel.depth,Channel.turn,turns] at a1 b1 e sw st <;> omega
      refine ⟨?_,?_,v⟩
      all_goals
        rcases lt_trichotomy s.i t.i with h | h | h
        · have := step h; omega
        · first | exact h | (rw [h] at n; omega)
        · have := step h; omega
  obtain ⟨i,j,v⟩ := key
  have mem := t.mem
  have eq : s.tick = t.tick := by
    have lab : s.tick.label = t.tick.label := by simp [Tick.label,j,v,sn,tn,sc,tc,sb,tb]
    rw [← hw,← hl,← he,← i] at mem
    rcases s.mem with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases mem with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · exact body_unique _ _ _ _ h2 h4 lab
    · omega
    · omega
    · have : Unique (drain s.w) := by
        refine .of_nodup ?_
        unfold drain
        split_ifs <;> simp [sweep,Channel.depth,List.range_succ,Tick.label,wait]
      exact this h2 h4 lab
  cases s; cases t
  simp only [Place.mk.injEq]
  exact ⟨hw,hl,he,i,eq⟩

end Lachesis.GatedDelta.Protocol

namespace Lachesis.GatedDelta.Scene
open Front Protocol
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k}

/-- **A wait has one cue** in its thread's script. -/
theorem waits_once {r r' : Nat} {s s' : Line} {w : MbWord} {m : Nat} (hs : (σ.lines t)[r]? = some s) (hs' : (σ.lines t)[r']? = some s')
    (tick : s.tick t = some (.wait w m)) (tick' : s'.tick t = some (.wait w m)) : r = r' := by
  obtain ⟨i,z,pos,op⟩ := locateTick (mark := Line.tick t) (by rw [σ.ticks]) hs tick
  obtain ⟨i',z',pos',op'⟩ := locateTick (mark := Line.tick t) (by rw [σ.ticks]) hs' tick'
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have same := sameWait (s := (⟨wp t,ln t,_,i,z,hl,pos.listed⟩ : Place k t.1)) (t := ⟨wp t,ln t,_,i',z',hl,pos'.listed⟩) op op' rfl rfl rfl
  have e3 : i = i' := congrArg Place.i same
  have e4 : z = z' := congrArg Place.tick same
  subst e3 e4
  exact pos.one pos' hl

/-- The item that waits, or arrives, stands at the cue that says so. -/
theorem anchor {a r : Nat} {x : Tree.Item} {s : Line} {o : MbOp} (hx : (σ.tags t)[a]? = some (some x)) (tick : x.act.tick = some o)
    (hs : (σ.lines t)[r]? = some s) (cue : s.tick t = some o) : σ.spot t a = r := by
  rcases (σ.placed t).fits hx with idle | ⟨s',hs',fit⟩
  · rw [idle.1] at tick; cases tick
  · have := fit.sync.1.symm.trans tick
    cases o with
    | wait w m => exact waits_once hs' hs this cue
    | arrive w m p => exact (σ.once rfl hs' hs this cue).2

end Lachesis.GatedDelta.Scene
#print axioms Lachesis.GatedDelta.Scene.anchor
