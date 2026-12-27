import Kernels.GatedDelta.ProtocolInjective

/-! # Three places that test the return parity

S at the start of a task, B before an update, and B draining the
last task. Only the first update of a later task lacks a predecessor
wait or a predecessor arrival in its own thread. -/

namespace Lachesis.GatedDelta.Protocol

open Front

def delivered : MbWord := ⟨.state,false,0⟩
def returned : MbWord := ⟨.state,true,0⟩
def rounded : MbWord := ⟨.rounded,false,0⟩

variable {k : KLaunch} {c m p : Nat} {s t : Place k c} {lead : Nat → Nat}

theorem Place.waiting {x : MbWord} (hs : s.op = .wait x m) :
    s.tick.seat = none ∧ s.tick.channel = x.channel ∧ s.tick.back = x.back ∧
    s.tick.channel.turn s.i (prior k c s.i + s.tick.j) s.tick.u +
      (if s.tick.back then 0 else 1) = m := by
  cases he : s.tick.seat <;> simp [op,Tick.op,he,Channel.take,Channel.give] at hs
  obtain ⟨rfl,rfl⟩ := hs
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Place.release (hs : s.op = .arrive returned m p) (sel : s.Selected lead) :
    p < 128 ∧ 32*s.w + s.lane = p + 128 ∧ s.tick.u = 0 := by
  obtain ⟨_,hb,seat,eq,_⟩ := s.arrived hs
  have owner := (body_assigned sel.1 s.lt _ _ _ hb _ seat).2
  have h : s.tick.channel = .state := congrArg MbWord.channel eq
  have b : s.tick.back = true := congrArg MbWord.back eq
  rw [h,b] at owner
  have u := (s.assigned hs sel).resolve_right (fun z => by cases z.2)
  change s.tick.u < 1 at u
  exact ⟨(s.mem.update s.lt hs).2.2,owner,by omega⟩

theorem Place.delivery (hs : s.op = .wait delivered (m+1)) :
    s.i < tasks k c ∧ s.tick ∈ body s.w s.lane s.elect (chunks k c s.i) ∧
    s.tick.j ≤ chunks k c s.i ∧ s.tick.u = 0 ∧
    prior k c s.i + s.i + s.tick.j = m := by
  obtain ⟨none,hy,hb,hm⟩ := s.waiting hs
  change s.tick.channel = .state at hy
  change s.tick.back = false at hb
  obtain ⟨hi,ht⟩ := s.mem.resolve_right (fun h => by
    have yes := (drain_wait h.2).2.1
    simp [hb] at yes)
  have hu := (body_recognized _ _ _ _ _ ht none (.inr hb)).2
  have hj := ((body_span (w := s.w) s.lt _ (chunkPairs _ _ _)).every _ ht).2.2.1.1
  simp [hy,hb,turns,Channel.turn] at hu hm
  exact ⟨hi,ht,by omega,by omega,by omega⟩

theorem sameDelivery (hs : s.op = .wait delivered (m+1)) (sel : s.Selected lead)
    (ht : t.op = .wait delivered (m+1)) (sel' : t.Selected lead)
    (seat : 32*s.w + s.lane = 32*t.w + t.lane) : s = t := by
  obtain ⟨_,sb,sj,su,sm⟩ := s.delivery hs
  obtain ⟨_,tb,tj,tu,tm⟩ := t.delivery ht
  obtain ⟨sn,sy,ss,_⟩ := s.waiting hs
  obtain ⟨tn,ty,ts,_⟩ := t.waiting ht
  obtain ⟨i,j⟩ := locate_unique (x := .state) (k := k) (c := c)
    (i := s.i) (l := t.i) (j := s.tick.j) (r := t.tick.j) (Nat.lt_succ_of_le sj)
    (Nat.lt_succ_of_le tj) (by simp [offset,extra,sm,tm])
  have sw := s.lt
  have tw := t.lt
  have w : s.w = t.w := by omega
  have l : s.lane = t.lane := by omega
  have e : s.elect = t.elect := by rw [sel.2,sel'.2,l,w]
  rw [w,l,e,i] at sb
  have z := body_unique _ _ _ _ sb tb
    (by simp [Tick.label,j,su,tu,sn,sy,ss,tn,ty,ts])
  cases s; cases t
  simp only [Place.mk.injEq]
  exact ⟨w,l,e,i,z⟩

private def queries (w n : Nat) (ts : List Tick) : Prop :=
  ∀ t ∈ ts, t.channel = .state → t.back = true → t.seat = none →
    (4 ≤ w ∧ w < 8 ∧ t = wait 0 0 .state true) ∨
      (w = 10 ∧ t.j < n ∧ t = wait (single t.j+39) t.j .state true 1)

private theorem cons {w n t xs} :
    queries w n (t::xs) ↔
    (t.channel = .state → t.back = true → t.seat = none →
      (4 ≤ w ∧ w < 8 ∧ t = wait 0 0 .state true) ∨
      (w = 10 ∧ t.j < n ∧ t = wait (single t.j+39) t.j .state true 1)) ∧
    queries w n xs := by simp [queries]

private theorem nil {w n} : queries w n [] := by simp [queries]

private theorem append {w n xs ys} :
    queries w n (xs ++ ys) ↔ queries w n xs ∧ queries w n ys := by
  simp [queries,or_imp,forall_and]

private theorem alt {w n xs ys} {b : Prop} [Decidable b] :
    queries w n (if b then xs else ys) ↔ (b → queries w n xs) ∧ (¬b → queries w n ys) := by
  split <;> simp_all

private theorem loop {w n f} {a : Nat} :
    queries w n ((List.range a).flatMap f) ↔ ∀ i < a, queries w n (f i) := by
  constructor
  · exact fun h i hi t ht => h t (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ht⟩)
  · intro h t ht
    obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp ht
    exact h _ (List.mem_range.mp hi) _ hf

set_option maxHeartbeats 1000000 in
private theorem body_queries (w lane n : Nat) (elect : Bool) :
    queries w n (body w lane elect n) := by
  unfold body
  split_ifs <;>
    simp [loop,cons,nil,append,alt,inverse,init,state,finish,first,load,fill,second,fetch,store,
      wait,post] <;> omega

theorem returnQuery {w lane n : Nat} {e : Bool} {t : Tick} (ht : t ∈ body w lane e n)
    (hy : t.channel = .state) (hb : t.back = true) (none : t.seat = Option.none) :
    (4 ≤ w ∧ w < 8 ∧ t = wait 0 0 .state true) ∨
      (w = 10 ∧ t.j < n ∧ t = wait (single t.j+39) t.j .state true 1) :=
  body_queries _ _ _ _ _ ht hy hb none

private theorem drain_queries {w : Nat} {z : Tick} (ht : z ∈ drain w)
    (hy : z.channel = .state) : w = 10 ∧ z.j = 0 ∧ z.u = 0 := by
  unfold drain at ht
  split_ifs at ht <;> simp [sweep,Channel.depth,List.range_succ] at ht
  all_goals repeat' rcases ht with rfl | ht
  all_goals simp_all [wait]

def Place.EarlierOp (s : Place k c) (op : MbOp) : Prop :=
  ∃ j z, listed k c s.w s.lane s.elect j z ∧ Earlier j z s.i s.tick ∧
    z.op j (prior k c j) = op

theorem Place.priorFinish {i : Nat} (lt : i < s.i) (hi : i < tasks k c)
    (lo : 4 ≤ s.w) (up : s.w < 8)
    (hm : prior k c i + chunks k c i + i = m)
    (hp : 32*s.w + s.lane = p+128) :
    s.EarlierOp (.arrive returned m p) := by
  refine ⟨i, post (pair (chunks k c i)+1) (chunks k c i) .state true p,
    .inl ⟨hi,?_⟩, .inl lt, ?_⟩
  · simp [body,not_lt.mpr lo,up,finish,hp]
  · simp [Tick.op,post,Channel.give,Channel.word,Channel.depth,Channel.turn,hm,returned,Nat.mod_one]

theorem Place.priorUpdate {i j : Nat} (hi : i < tasks k c) (warp : s.w = 10)
    (hj : j < chunks k c i)
    (lt : i < s.i ∨ i = s.i ∧ single j+39 < s.tick.rank)
    (hm : prior k c i + j + i + 1 = m) :
    s.EarlierOp (.wait returned m) := by
  refine ⟨i,wait (single j+39) j .state true 1,.inl ⟨hi,?_⟩,lt,?_⟩
  · simp only [body,warp,show ¬10 < 4 by decide,show ¬10 < 8 by decide,
      show (10:Nat) ≠ 8 by decide, show (10:Nat) ≠ 9 by decide,↓reduceIte]
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,by simp [second]⟩
  · simp [Tick.op,wait,Channel.take,Channel.word,Channel.depth,Channel.turn,hm,returned,Nat.mod_one]

/-- The three possible predecessors used for a 328 wait. -/
theorem Place.returnPaths (hs : s.op = .wait returned (m+1)) (pos : 0 < m)
    (counts : ∀ i < tasks k c, 0 < chunks k c i) :
    s.EarlierOp (.wait returned m) ∨
    (∃ p, s.EarlierOp (.arrive returned m p)) ∨
    (∃ i, s.i = i+1 ∧ m = prior k c (i+1) + (i+1) ∧
      s.EarlierOp (.wait rounded (prior k c (i+1)+1))) := by
  obtain ⟨none,hy,hb,hm⟩ := s.waiting hs
  change s.tick.channel = .state at hy
  change s.tick.back = true at hb
  simp [hy,hb,Channel.turn] at hm
  rcases s.mem with ⟨hi,ht⟩ | ⟨drainTask,ht⟩
  · rcases returnQuery ht hy hb none with ⟨lo,up,eq⟩ | ⟨warp,hj,eq⟩
    · simp [eq,wait] at hm
      cases task : s.i with
      | zero => simp [task,prior] at hm
      | succ i =>
        rw [task,prior] at hm
        exact .inr (.inl ⟨32*s.w+s.lane-128,s.priorFinish (i := i) (by omega) (by omega)
          lo up (by omega) (by omega)⟩)
    · have hu : s.tick.u = 1 := congrArg Tick.u eq
      have rank : s.tick.rank = single s.tick.j + 39 := congrArg Tick.rank eq
      cases chunk : s.tick.j with
      | succ j =>
        left
        apply s.priorUpdate hi warp (j := j) (by omega) (.inr ⟨rfl,?_⟩) (by omega)
        rw [rank,chunk]
        unfold single pair
        omega
      | zero =>
        cases task : s.i with
        | zero => simp [chunk,task,prior,hu] at hm; omega
        | succ i =>
          right; right
          refine ⟨i,rfl,by rw [task] at hm; omega,s.i,wait (single 0+13) 0 .rounded false,
            .inl ⟨hi,?_⟩,.inr ⟨rfl,by simp [rank,chunk,wait]⟩,?_⟩
          · simp only [body,warp,show ¬10 < 4 by decide,show ¬10 < 8 by decide,
              show (10:Nat) ≠ 8 by decide, show (10:Nat) ≠ 9 by decide,↓reduceIte]
            exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),by simp [second]⟩
          · simp [Tick.op,wait,Channel.take,Channel.word,Channel.depth,Channel.turn,
              task,rounded,Nat.mod_one]
  · have hd := drain_queries ht hy
    have ht0 : 0 < tasks k c := Nat.succ_pos _
    cases task : tasks k c with
    | zero => omega
    | succ i =>
      have hi : i < tasks k c := by omega
      have := counts i hi
      rw [drainTask,task,prior] at hm
      exact .inl (s.priorUpdate hi hd.1 (j := chunks k c i-1)
        (by omega) (.inl (by omega)) (by omega))

end Lachesis.GatedDelta.Protocol
