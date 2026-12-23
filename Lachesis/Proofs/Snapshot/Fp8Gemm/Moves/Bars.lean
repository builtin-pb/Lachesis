import Proofs.Snapshot.Fp8Gemm.Moves.Warp
import Proofs.Snapshot.Fp8Gemm.Crews

/-! # The output warps of a CTA hold each other up at no barrier

The 128 output lanes of a CTA go through one word of meetings and barriers each visit. A lane at a barrier has met its
warp there, and lacks a lane that has used the barrier less often, which is further behind. So the lane furthest behind
is at neither, and the four warps move on together through whatever holds them by nothing else. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {r : Fin 4} {x : Actor}
  {t : Thread ℓ} {s : Bool} {i j k n m : Nat} {word : List Nat}
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v y) k

/-- The lines of the epilogue's barrier, or of the one the MMA warp arrives at. -/
def bars (s : Bool) (p : Nat) : Bool := (Crews.table.map (·.1)).contains p && (Crews.six p == s)

set_option maxRecDepth 64000 in
theorem bars_meet : (Crews.table.map (·.1)).all (Trace.meeting program.body) = true := by by_reduction

theorem on_meeting {p : Nat} (on : bars s p) : Trace.meeting program.body p := by
  have := (Bool.and_eq_true_iff.mp on).1
  exact List.all_eq_true.mp bars_meet p (by simpa using this)

include f

/-- A barrier's record past its meeting. -/
theorem bar_record {out : StepOut Loc} (row : (C.runs t)[k]? = some out) (on : bars s (S(t,k)).pc)
    (ok : (S(t,k+1)).fault = false ∨ Blocks out) : Named.Hit C.runs t.1 (Crews.name s) t k := by
  obtain ⟨site,kind⟩ := Bool.and_eq_true_iff.mp on
  have live := (List.getElem?_eq_some_iff.mp row).1
  have step := (C.tape t).step row
  rw [← f.actual] at step
  simp only [List.contains_iff_mem,List.mem_map] at site
  obtain ⟨⟨p,g,m,w⟩,mem,pc⟩ := site
  have good := List.all_eq_true.mp Crews.sites _ mem
  simp only [Crews.good,Bool.and_eq_true,beq_iff_eq] at good
  have line := good.1.1.2
  dsimp only at pc
  rw [pc] at line
  obtain ⟨id,cnt,_⟩ := Crews.operands v live.le line
  have run := took line rfl (Warp.stepFacts step).1 step
  obtain ⟨z,step⟩ := run
  obtain ⟨mt,id',m',k',a',b',hid,_,_,⟨rfl,bad⟩|⟨rfl,_⟩⟩ := Named.shape (by cases w <;> simp) step
  · rcases ok with ok|ok
    · rw [ok] at bad; cases bad
    simp [Blocks,meetEv] at ok
  have same : id' = Crews.name s := by
    simp only [TState.barId,id,Option.bind_eq_bind,Option.bind_some,Crews.number,beq_iff_eq.mp kind] at hid
    cases s <;> simpa [Crews.name,eq_comm] using hid
  subst id'
  refine ⟨_,row,.own (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))
    (List.mem_singleton.2 rfl) ?_ rfl⟩
  exact List.mem_singleton.2 (congrFun (Warp.env_bar ..) _).symm

/-- A lane past a line used the barrier there. -/
theorem hit_iff (lt : j < f.stop x) :
    Named.Hit C.runs (T x).1 (Crews.name s) (T x) j ↔ bars s (S(T x,j)).pc := by
  constructor
  · rintro ⟨out,row,hit⟩
    obtain ⟨_,kind,site,_⟩ := Crews.touched v row hit
    unfold bars; rw [site,kind]; simp
  intro on
  have row := List.getElem?_eq_getElem (f.record lt)
  exact bar_record f row on (.inl (by rw [f.actual]; exact (f.cursor x).clean lt))

/-- A lane stopped at a line of the epilogue's barriers waits for its warp, or for the barrier. -/
theorem bar_wait (wait : C.Waiting t k) (on : bars s (S(t,k)).pc) :
    C.Joining t k ∨ Warp.Early C.X C.D t (.meet t.1 (t.2.val/32) (C.clock t k)) ∧
      Named.Waits C.runs t.1 (Crews.name s) t k ∧ ∃ b, C.X.WaitsAt C.D b ∧ C.name b = .own t k 3 0 := by
  have row := List.getElem?_eq_getElem (C.record wait)
  have hit := bar_record f row on (.inr (C.blocks wait row))
  obtain ⟨out,row',touch⟩ := id hit
  cases row.symm.trans row'
  obtain ⟨_,_,_,mt,y,z,shape,_⟩ := Crews.touched v row touch
  rw [f.actual] at shape
  refine (C.met (Halt.whole h) wait row (by rw [shape])).imp_right ?_
  rintro ⟨early,b,k',j,a,pause,pos,part,test⟩
  simp only [barEvs,List.cons_append,List.nil_append] at part
  by_cases arrives : (S(t,k)).pc = 817
  · rw [← f.actual,arrives] at part
    rcases k' with _|k' <;> rcases j with _|j <;> simp at part
    subst a; contradiction
  refine ⟨early,(Crews.waiting v).mpr ⟨hit,arrives⟩,b,pause,?_⟩
  rw [← f.actual,show ((S(t,k)).pc != 817) = true by simpa using arrives] at part
  rcases k' with _|_|k' <;> rcases j with _|j <;> simp at part
  · subst a; contradiction
  exact pos

/-- The output lanes of rank `r`. -/
def crew (r : Fin 4) (y : Fin 4 × Fin 32) : Actor := ((r,⟨y.1.val+4,by omega⟩),y.2)

/-- The four output warps of rank `r` have passed their records `q`, each warp at one count of meetings, and all at one
count of uses of a barrier. -/
structure Together (f : Halt v u) (r : Fin 4) (s : Bool) (q : Actor → Nat) : Prop where
  level : ∀ w : Fin 4, Level f r ⟨w.val+4,by omega⟩ fun l => q (crew r (w,l))
  uses : ∀ y y', Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y)) (q (crew r y)) =
    Named.turn C.runs (T (crew r y')).1 (Crews.name s) (T (crew r y')) (q (crew r y'))

omit f in
theorem crew_covers {t : Thread ℓ} {y : Fin 4 × Fin 32} (cta : t.1 = (T (crew r y)).1) (warp : 4 ≤ t.2.val/32) :
    ∃ y', T (crew r y') = t := by
  obtain ⟨z,rfl⟩ := place_covers h (u := u) (t := t) (by unfold InCluster; rw [cta]; exact local_to h u _)
  have rank := congrArg (fun c : Fin ℓ.nctas => ℓ.clusters.rank c) cta
  simp only [place_rank] at rank
  rw [place_warp] at warp
  obtain ⟨⟨r',w⟩,l⟩ := z
  obtain rfl : r' = r := Fin.ext rank
  have big : 4 ≤ w.val := warp
  refine ⟨(⟨w.val-4,by omega⟩,l),?_⟩
  have : (⟨w.val-4+4,by omega⟩ : Fin 8) = w := Fin.ext (by dsimp only; omega)
  simp only [crew,this]

variable {f} {p q : Actor → Nat}

/-- The uses of the barrier between a lane's place in the word and its start. -/
theorem uses_at (y : Fin 4 × Fin 32) (path : (v.run (T (crew r y))).Score (p (crew r y)) (q (crew r y)) word)
    (lo : p (crew r y) ≤ i) (hi : i ≤ q (crew r y)) (le : i ≤ f.stop (crew r y)) :
    Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y)) i =
      Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y)) (p (crew r y)) +
        (word.take (C.place (T (crew r y)) (p (crew r y)) i)).countP (bars s) :=
  (Named.turn_word (f.cursor _) (f.actual _) straight path (fun _ lt => hit_iff f lt)
    (fun _ _ on => on_meeting on) lo hi le).2

include f in
/-- A lane has arrived for each use of the barrier before its stop. -/
theorem arrivals (lt : k < Named.turn C.runs (T x).1 (Crews.name s) (T x) (f.stop x)) :
    ∃ j e, Named.Hit C.runs (T x).1 (Crews.name s) (T x) j ∧ Named.turn C.runs (T x).1 (Crews.name s) (T x) j = k ∧
      C.label e = .own (T x) j 2 0 := by
  obtain ⟨j,less,hit,eq⟩ := Named.turn_prior lt
  obtain ⟨out,b,row,shape⟩ := (Crews.crew v (T x).1 s).arrive hit
  obtain ⟨e,pos⟩ := f.event less row (k := 2) (m := 0) (by rw [shape.own]; rfl)
  exact ⟨j,e,hit,eq,f.aligned ▸ pos⟩

omit f in
theorem countP_take {on : Nat → Bool} (le : n ≤ m) : (word.take n).countP on ≤ (word.take m).countP on :=
  (List.take_prefix_take_left le).sublist.countP_le

omit f in
/-- Barrier 1 is the output lanes' own. -/
theorem own_barrier {t t' : Thread ℓ} (mem : t ∈ Crews.seats t'.1 false) : ¬t.2.val/32 < 4 := by
  have := (Crews.mem_seats.mp mem).2
  simp [Crews.uses] at this
  omega

theorem Together.advance (here : Together f r s p) (path : ∀ y, (v.run (T (crew r y))).Score (p (crew r y)) (q (crew r y)) word)
    (short : ∀ y, p (crew r y) ≤ f.stop (crew r y) → f.stop (crew r y) < q (crew r y) →
      C.Joining (T (crew r y)) (f.stop (crew r y)) ∨
        C.Waiting (T (crew r y)) (f.stop (crew r y)) ∧ bars s (S(T (crew r y),f.stop (crew r y))).pc)
    (outside : ∀ y n p', word[n]? = some p' → bars s p' → ∀ t ∈ Crews.seats (T (crew r y)).1 s, t.2.val/32 < 4 →
      ∀ k ≤ Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y)) (p (crew r y)) +
        (word.take n).countP (bars s), ∃ j e,
        Named.Hit C.runs (T (crew r y)).1 (Crews.name s) t j ∧
          Named.turn C.runs (T (crew r y)).1 (Crews.name s) t j = k ∧ C.label e = .own t j 2 0) :
    Together f r s q := by
  have reach (y : Fin 4 × Fin 32) : p (crew r y) ≤ f.stop (crew r y) := (here.level y.1).reached y.2
  have ticks' (y : Fin 4 × Fin 32) := (f.cursor (crew r y)).ticks (f.actual _) straight (p (crew r y))
  have total (y : Fin 4 × Fin 32) (hy : q (crew r y) ≤ f.stop (crew r y)) :
      C.clock (T (crew r y)) (q (crew r y)) = C.clock (T (crew r y)) (p (crew r y)) + word.length := by
    have := (path y).finish (hy.trans (f.cursor _).bound) (fun k lo hi => ticks' y lo (hi.trans_le hy))
    rwa [f.actual] at this
  have full (y : Fin 4 × Fin 32) (hy : q (crew r y) ≤ f.stop (crew r y)) :
      Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y)) (q (crew r y)) =
        Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y)) (p (crew r y)) + word.countP (bars s) := by
    rw [uses_at y (path y) (path y).le le_rfl hy,Stall.place,total y hy,Nat.add_sub_cancel_left,List.take_length]
  have all : ∀ y, q (crew r y) ≤ f.stop (crew r y) := by
    refine Stall.advance (lane := fun y => T (crew r y)) (Halt.whole h) straight Halt.plain
      (fun y t cta warp => crew_covers (y := y) cta (by rw [warp,place_warp]; simp [crew])) (fun y => f.cursor _) v.run f.actual
      (fun y => p (crew r y)) (fun y => q (crew r y)) reach (fun y y' _ warp => ?_) path (fun y lt => ?_)
    · obtain ⟨w,l⟩ := y; obtain ⟨w',l'⟩ := y'
      rw [place_warp,place_warp] at warp
      obtain rfl : w' = w := Fin.ext (by simpa [crew] using warp)
      exact (here.level w').same l l'
    have lt : f.stop (crew r y) < q (crew r y) := lt
    rcases short y (reach y) lt with join|⟨wait,on⟩
    · exact .inl join
    refine (bar_wait f wait on).imp_right fun ⟨early,waits,b,pause,here'⟩ => ⟨early,?_⟩
    have index := v.index
    rw [f.aligned] at index
    obtain ⟨t,mem,k,le,no⟩ := Named.owed index (Crews.crew v (T (crew r y)).1 s) pause here' waits
    obtain ⟨cta,uses⟩ := Crews.mem_seats.mp mem
    obtain ⟨n,number,letter⟩ := (path y).predict (reach y) lt (C.record wait) (ticks' y) (on_meeting on)
    rw [f.actual] at number
    change C.clock _ _ = C.clock _ _ + n at number
    have place : C.place (T (crew r y)) (p (crew r y)) (f.stop (crew r y)) = n := by unfold Stall.place; omega
    have mine := uses_at (s := s) y (path y) (reach y) lt.le le_rfl
    rw [place] at mine
    rw [mine] at le
    obtain ⟨y',rfl⟩ := crew_covers (h := h) (u := u) (r := r) (y := y) cta (by
      by_contra! low
      exact no (outside y n _ letter on t mem low k le))
    have same : (T (crew r y')).1 = (T (crew r y)).1 := rfl
    have few : Named.turn C.runs (T (crew r y)).1 (Crews.name s) (T (crew r y')) (f.stop (crew r y')) ≤ k := by
      by_contra! more
      exact no (arrivals more)
    have next : (word.take (n+1)).countP (bars s) = (word.take n).countP (bars s) + 1 := by
      rw [List.take_add_one,letter]
      simp [List.countP_append,on]
    have start := here.uses y y'
    have near : f.stop (crew r y') < q (crew r y') := by
      by_contra! done
      have a := full y' done
      have b : Named.turn C.runs (T (crew r y')).1 (Crews.name s) (T (crew r y')) (q (crew r y')) ≤
        Named.turn C.runs (T (crew r y')).1 (Crews.name s) (T (crew r y')) (f.stop (crew r y')) := tally.mono _ done
      have c : (word.take (n+1)).countP (bars s) ≤ word.countP (bars s) := (List.take_sublist _ _).countP_le
      rw [same] at a b start
      omega
    have other := uses_at (s := s) y' (path y') (reach y') near.le le_rfl
    rw [same] at other start
    rw [place]
    rcases lt_trichotomy (C.place (T (crew r y')) (p (crew r y')) (f.stop (crew r y'))) n with less|equal|more
    · exact ⟨y',near,.inl less⟩
    · refine ⟨y',near,.inr ⟨equal,?_⟩⟩
      rcases short y' (reach y') near with join|⟨wait',on'⟩
      · exact join
      rcases bar_wait f wait' on' with join|⟨_,waits',b',pause',at'⟩
      · exact join
      have crew' := Crews.crew v (T (crew r y')).1 s
      have hit := crew'.only waits'
      obtain ⟨out,x,row,shape⟩ := crew'.arrive hit
      obtain ⟨e,atE,_⟩ := C.prior pause' at' (j := f.stop (crew r y')) (n := 2) (l := 0) (.inr ⟨rfl,by decide⟩)
        (by rw [ownAt,row,Option.bind_some,shape.own]; rfl)
      rw [equal] at other
      exact (no ⟨_,e,hit,by omega,atE⟩).elim
    have := countP_take (word := word) (on := bars s) (show n+1 ≤ _ from more)
    omega
  refine ⟨fun w => ⟨fun l => all (w,l),fun l l' => ?_⟩,fun y y' => ?_⟩
  · have one := total (w,l) (all _); have two := total (w,l') (all _)
    have three := (here.level w).same l l'
    exact (one.trans (congrArg (· + word.length) three)).trans two.symm
  rw [full y (all y),full y' (all y'),here.uses y y']

end Lachesis.Gemm.Moves
