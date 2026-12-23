import Proofs.Snapshot.Fp8Gemm.Moves.Room
import Proofs.Snapshot.Fp8Gemm.Moves.Farewell

/-! # The permit and the free wait for nobody

A paired permit or free may wait until the other CTA's allocator shows the same step done. Both warps of a pair reach
both steps, and each one's first lane has done its step before it could wait there. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC Grant

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {r : Fin 4} {l : Fin 32} {i j k n p : Nat} (acc : Accum.Team v u win)
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k

/-- At line `p` every record of an MMA lane begins with the warp's meeting. -/
def Gathers (v : View h C.runs C.H) (p : Nat) : Prop := ∀ (t : Thread ℓ) k out, (C.runs t)[k]? = some out →
  ((v.run t).st k).pc = p → Blocks out → ∃ a mt rest,
    out.own = syncEvs ((ℓ.prog program).env t) ((v.run t).st k) a false mt ++ rest

include f

/-- Where a warp has come to a meeting, each of its lanes has arrived. -/
theorem all_early (meets : Trace.meeting program.body p) (shape : Gathers v p) {g : Fin 32 → Nat} (here : Level f r 0 g)
    (at_ : ∀ l, S(mma r l,g l).pc = p) (sites : onlyAt p (p+1) [p] program.body) (l : Fin 32) :
    Warp.Early C.X C.D (T (mma r l)) (.meet (T (mma r l)).1 ((T (mma r l)).2.val/32) (C.clock (T (mma r l)) (g l))) := by
  have reach : g l ≤ f.stop (mma r l) := here.reached l
  have cut := (f.cursor (mma r l)).bound
  rcases reach.eq_or_lt with stop|lt
  · obtain ⟨wait,_⟩ := held f (x := mma r l) sites (by rw [← stop,at_ l]) (by rw [← stop,at_ l]; exact Nat.lt_succ_self _)
    have row := List.getElem?_eq_getElem (C.record wait)
    obtain ⟨a,mt,rest,own⟩ := shape _ _ _ row (by rw [← stop]; exact at_ l) (C.blocks wait row)
    rw [f.actual] at own
    rw [stop]
    rcases C.met (Halt.whole h) wait row own with join|⟨early,_⟩
    · exact join.1
    exact early
  refine (f.cursor (mma r l)).arrived Halt.plain ?_
  have one := ((f.cursor (mma r l)).ticks (f.actual _) straight (g l) le_rfl lt).1
  rw [f.actual,show Trace.meeting ((ℓ.prog program).env (T (mma r l))).code ((C.tape (T (mma r l))).st (g l)).pc = true by
    rw [← f.actual,at_ l]; exact meets] at one
  have := Stall.mono (c := C) (t := T (mma r l)) (show g l+1 ≤ f.stop (mma r l) from lt) cut
  change C.clock _ (g l+1) = C.clock _ (g l) + 1 at one
  omega

/-- So the meeting holds none of them. -/
theorem gathered (meets : Trace.meeting program.body p) (shape : Gathers v p) {g : Fin 32 → Nat} (here : Level f r 0 g)
    (at_ : ∀ l, S(mma r l,g l).pc = p) (sites : onlyAt p (p+1) [p] program.body) (l : Fin 32) (eq : f.stop (mma r l) = g l) :
    ¬C.Joining (T (mma r l)) (f.stop (mma r l)) := by
  intro join
  obtain ⟨t,cta,warp,absent⟩ := join.lacks (Halt.whole h)
  obtain ⟨l',rfl⟩ := mates (h := h) (u := u) (r := r) (w := 0) (l := l) (t := t) cta warp
  have same : C.clock (T (mma r l)) (f.stop (mma r l)) = C.clock (T (mma r l')) (g l') := by rw [eq]; exact here.same l l'
  rw [same,← cta,← warp] at absent
  exact absent (all_early f meets shape here at_ sites l')

omit f in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem permit_sites : onlyAt 1026 1027 [1026] program.body ∧ onlyAt 1080 1081 [1080] program.body ∧
    onlyAt 1025 1026 [] program.body ∧ Trace.Score.scan 1025 1026 [] program.body ∧ intact 1025 1026 [] program.body ∧
    Trace.meeting program.body 1026 ∧ Trace.meeting program.body 1080 ∧ Trace.meeting program.body 1025 = false :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

omit f in
theorem mate_place (r : Fin 4) (l l' : Fin 32) : mate ℓ (T (mma r l)).1 = (T (mma (across r) l')).1.val := by
  have rank : ℓ.clusters.rank (T (mma r l)).1 = r := place_rank h u _
  have flip : r.val ^^^ 1 = (across r).val := (by decide : ∀ r : Fin 4, r.val ^^^ 1 = (across r).val) r
  unfold mate
  rw [rank,flip]
  exact place_home h u (mma r l) (across r).isLt

omit f in
include v in
/-- A stopped wait on an allocator, whose answer a change made and no later change undoes. -/
theorem answered {b : C.E} {t : Thread ℓ} {k st m : Nat} {cnd : Cond} {y : Val} (pause : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t (t,k) st (.acc ⟨[.alloc m],.read .weak (.wait cnd) y⟩)) {r : {e // C.D e}} (er : Edits C.H m r)
    {P : TmemState → Prop} (first : ∃ s, C.H.wv r = .tmem s ∧ P s)
    (keep : ∀ o, Made o → ∀ s, P s → ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ P s')
    (ans : ∀ s, P s → cnd.eval (.tmem s) = some true) : False := by
  obtain ⟨z,O,fz,base⟩ := word_object v m
  have act : ∀ {e}, Edits C.H m e → C.H.Reads e ∧ C.H.Writes e ∧ C.H.obj e :=
    fun e => ⟨(edit_facts v e).1,e.1,(edit_facts v e).2.2.1⟩
  obtain ⟨x,which,wx,fx,latest⟩ := O.latest v.admitted act (edits_finite v m)
  have over := O.overlap (O.exactBytes _ er) (fun _ => Iff.rfl)
  have le := latest r er.1 over
  have ex : Edits C.H m x := by
    rcases which with rfl|ex
    · rcases le with e|co
      · exact e ▸ er
      exact (v.admitted.wf.co_irrefl _ (v.admitted.wf.co_trans _ _ _ (O.first v.admitted act er) co
        (O.overlap (fun _ => Iff.rfl) (fun _ => Iff.rfl)))).elim
    exact ex
  obtain ⟨s,value,ps⟩ := onward (v := v) O er first keep ex (le.imp Eq.symm id)
  have inX : C.H.In x (.alloc m) := by rw [fx,Exec.In,fz]; exact List.mem_singleton.2 rfl
  have fp : C.X.fp b = [.alloc m] := by rw [Exec.fp,ev]; rfl
  refine Exec.AnswersLast.not_blocked (H := C.H) (b := b) ⟨.tmem s,rfl,⟨x,.alloc m,by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl,
    wx,inX,fun w hw iw co => ?_⟩,fun w l hb hw iw last => ?_,?_⟩ (C.denied b pause)
  · have ov : C.H.Overlap w z := ⟨.alloc m,iw,by rw [Exec.In,fz]; exact List.mem_singleton.2 rfl⟩
    rcases latest w hw ov with rfl|co'
    · exact v.admitted.wf.co_irrefl _ co
    exact v.admitted.wf.co_irrefl _ (v.admitted.wf.co_trans _ _ _ co co' ⟨_,inX,inX⟩)
  · rw [Exec.In,fp,List.mem_singleton] at hb
    subst hb
    have ov : C.H.Overlap w z := ⟨.alloc m,iw,by rw [Exec.In,fz]; exact List.mem_singleton.2 rfl⟩
    rcases latest w hw ov with rfl|co'
    · exact value
    exact (last x wx inX co').elim
  have none : C.X.grant? b = none := by simp [Exec.grant?,ev]
  rw [none]
  simp [Exec.acc?,ev,Op.mapR,Op.withVal,Op.answers,ans s ps]

/-- A lane that has come to a step and is not held by its meeting has done each stage, or waits at one no later. -/
theorem reach_stage {x : Actor} {out : StepOut Loc} {a : Nat} {mt : Meet} {rest : List (List (Ev Loc))} {m : Nat}
    (le : k ≤ f.stop x) (row : (C.runs (T x))[k]? = some out)
    (own : out.own = syncEvs ((ℓ.prog program).env (T x)) S(x,k) a false mt ++ rest)
    (wait : k = f.stop x → C.Waiting (T x) (f.stop x)) (free : k = f.stop x → ¬C.Joining (T x) (f.stop x))
    {ev : Ev Loc} (at_ : (rest[m]?).bind (·[j]?) = some ev) :
    (∃ e, v.name e = .own (T x) k (m+2) j) ∨ ∃ b m' j' y, m' ≤ m ∧ C.X.WaitsAt C.D b ∧ C.name b = .own (T x) k (m'+2) j' ∧
      (rest[m']?).bind (·[j']?) = some (.acc y) ∧ y.op.blocks = true := by
  have part : (out.own[m+2]?).bind (·[j]?) = some ev := by rw [own]; simpa [syncEvs] using at_
  rcases le.eq_or_lt with rfl|lt
  · rw [f.actual] at own
    obtain ⟨_,b,m',j',y,pause,pos,rest',blocks⟩ := (C.met (Halt.whole h) (wait rfl) row own).resolve_left (free rfl)
    rcases Nat.lt_or_ge m m' with later|le
    · obtain ⟨e,he,_⟩ := C.prior (j := f.stop x) (n := m+2) (l := j) pause pos (.inr ⟨rfl,by omega⟩) (by rw [ownAt,row]; exact part)
      exact .inl ⟨e,by rw [f.aligned]; exact he⟩
    exact .inr ⟨b,m',j',y,le,pause,pos,rest',blocks⟩
  exact .inl (f.event lt row part)

/-- In particular a first stage that does not wait. -/
theorem first_done {x : Actor} {out : StepOut Loc} {a : Nat} {mt : Meet} {S : List (Ev Loc)} {rest : List (List (Ev Loc))}
    (le : k ≤ f.stop x) (row : (C.runs (T x))[k]? = some out)
    (own : out.own = syncEvs ((ℓ.prog program).env (T x)) S(x,k) a false mt ++ (S :: rest))
    (quiet : ∀ y, .acc y ∈ S → y.op.blocks = false) (wait : k = f.stop x → C.Waiting (T x) (f.stop x))
    (free : k = f.stop x → ¬C.Joining (T x) (f.stop x)) {ev : Ev Loc} (at_ : S[j]? = some ev) :
    ∃ e, v.name e = .own (T x) k 2 j := by
  refine (reach_stage f (m := 0) le row own wait free (by simpa using at_)).resolve_right ?_
  rintro ⟨b,m',j',y,small,_,_,part,blocks⟩
  obtain rfl : m' = 0 := by omega
  rw [quiet y (List.mem_of_getElem? (by simpa using part))] at blocks
  cases blocks

omit f in
include h in
theorem peer_events {t : Thread ℓ} {blk : Bool} {cnd : Cond} {w : Val} {y : Access Loc Empty .thread}
    (at_ : ((((ℓ.prog program).env t).peerWait (.alloc t.1) blk cnd w)[k]?).bind (·[j]?) = some (.acc y)) :
    y = ⟨[.alloc (mate ℓ t.1)],.read .weak (.wait cnd) w⟩ := by
  rw [waits_peer h] at at_
  cases blk with
  | false => simp at at_
  | true => rcases k with _|k <;> rcases j with _|j <;> simp at at_; exact at_.symm

theorem real (t : Thread ℓ) : (v.run t).Sound := fun k out row => by
  rw [f.actual]; exact (C.tape t).step row

/-- A lane that has come to a line and goes past it, or waits there, has met its warp there. -/
theorem spoke {x : Actor} {out : StepOut Loc} (le : k ≤ f.stop x) (wait : k = f.stop x → C.Waiting (T x) (f.stop x))
    (row : (C.runs (T x))[k]? = some out) : S(x,k+1).fault = false ∨ Blocks out := by
  rcases le.eq_or_lt with rfl|lt
  · exact .inr (C.blocks (wait rfl) row)
  exact .inl (by rw [f.actual]; exact (f.cursor x).clean lt)

/-- A line where every MMA warp comes together is met by each lane at that record alone. -/
theorem alone {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = p) (once : Interval.check ⟨0,p,[]⟩ program.body)
    (on : forwards program.body p (p+1)) (wait : C.Waiting (T (mma r l)) (f.stop (mma r l))) (pc : S(mma r l,f.stop (mma r l)).pc = p) :
    g l = f.stop (mma r l) :=
  (v.run _).once (real f _) once on ((here.reached l).trans_lt (C.record wait)) (C.record wait) (at_ l) pc

/-- A level warp comes to the end of a stretch without meetings together. -/
theorem lined {from' : Fin 32 → Nat} {a : Nat} (here : Level f r 0 from') (start : ∀ l, S(mma r l,from' l).pc = a) (free : onlyAt a p [] program.body)
    (scan : Trace.Score.scan a p [] program.body) (path : intact a p [] program.body) :
    ∃ g : Fin 32 → Nat, Level f r 0 g ∧ ∀ l, S(mma r l,g l).pc = p := by
  choose g go _ using fun l => (v.run (T (mma r l))).cross (i := from' l) path
    (fun _ => by rw [start]; exact ⟨le_rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp path).1⟩)
  have here : Level f r 0 g := by
    refine here.advance (word := []) (fun l => Trace.Score.of_passage (go l) (fun _ => start l) scan) (fun l lo up => ?_)
    have region := (go l).inside lo up (f.cursor (mma r l)).bound
    exact (held f (x := mma r l) free region.1 region.2).2.resolve_right (by simp)
  exact ⟨g,here,fun l => (go l).endAt ((here.reached l).trans (f.cursor (mma r l)).bound)⟩

/-- What a warp's first lane does at a line where it has come together: a record, which waits if the lane goes no further. -/
theorem first_row {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = p) (sites : onlyAt p (p+1) [p] program.body) :
    ∃ out, (C.runs (T (mma r 0)))[g 0]? = some out ∧ g 0 < (C.runs (T (mma r 0))).length ∧
      (g 0 = f.stop (mma r 0) → C.Waiting (T (mma r 0)) (f.stop (mma r 0))) ∧ (S(mma r 0,g 0+1).fault = false ∨ Blocks out) := by
  have reach : g 0 ≤ f.stop (mma r 0) := here.reached 0
  have wait (eq : g 0 = f.stop (mma r 0)) : C.Waiting (T (mma r 0)) (f.stop (mma r 0)) :=
    (held f (x := mma r 0) sites (by rw [← eq,at_]) (by rw [← eq,at_]; exact Nat.lt_succ_self _)).1
  have live : g 0 < (C.runs (T (mma r 0))).length := by
    rcases reach.eq_or_lt with eq|lt
    · rw [eq]; exact C.record (wait eq)
    exact f.record lt
  exact ⟨_,List.getElem?_eq_getElem live,live,wait,spoke f reach wait (List.getElem?_eq_getElem live)⟩

theorem yields : Gathers v 1026 := by
  intro t k out row pc blocks
  rcases yielded v (real f _ row) pc with ⟨⟨i,rfl⟩,_⟩|⟨mt,w,w',blk,rfl⟩
  · simp [Blocks,meetEv] at blocks
  exact ⟨_,_,_,rfl⟩

/-- A lane held at a step beyond its meeting and the step itself waits on the other CTA's allocator. -/
theorem peer_wait {x : Actor} {out : StepOut Loc} {a : Nat} {mt : Meet} {S : List (Ev Loc)} {blk : Bool} {cnd : Cond} {w : Val}
    (wait : C.Waiting (T x) (f.stop x)) (free : ¬C.Joining (T x) (f.stop x)) (row : (C.runs (T x))[f.stop x]? = some out)
    (own : out.own = syncEvs ((ℓ.prog program).env (T x)) S(x,f.stop x) a false mt ++
      ((if (T x).2.val % 32 = 0 then [S] else []) ++ ((ℓ.prog program).env (T x)).peerWait (.alloc (T x).1) blk cnd w))
    (quiet : ∀ y, .acc y ∈ S → y.op.blocks = false) :
    ∃ b st, C.X.WaitsAt C.D b ∧ C.X.ev b = .own (T x) (T x,f.stop x) st
      (.acc ⟨[.alloc (mate ℓ (T x).1)],.read .weak (.wait cnd) w⟩) := by
  rw [f.actual] at own
  obtain ⟨_,b,k,j,y,pause,pos,part,test⟩ := (C.met (Halt.whole h) wait row own).resolve_left free
  have ev := Prog.ev_own (x := .acc y) C.index.atName pos (by rw [ownAt,row,Option.bind_some,own]; simpa [syncEvs] using part)
  have same : y = ⟨[.alloc (mate ℓ (T x).1)],.read .weak (.wait cnd) w⟩ := by
    by_cases lane : (T x).2.val % 32 = 0
    · rw [ite_eq_left lane] at part
      rcases k with _|k
      · have := quiet y (List.mem_of_getElem? (by simpa using part))
        rw [this] at test; cases test
      exact peer_events (h := h) (k := k) (j := j) (by simpa using part)
    rw [ite_eq_right lane] at part
    exact peer_events (h := h) (k := k) (j := j) (by simpa using part)
  subst same
  exact ⟨b,_,pause,ev⟩

omit f in
/-- A change's event, from its stage. -/
theorem edit_of {t : Thread ℓ} {st m : Nat} {o : Upd} {q : Option (Use .thread)} {w : Val} {e : {e // C.D e}} (pos : v.name e = .own t k st j)
    (at_ : ownAt C.runs t k st j = some (.acc ⟨[.alloc m],.rmw .weak o q w⟩)) :
    Edits C.H m e ∧ C.H.ev e = .own t (t,k) st (.acc (Access.mk [.alloc m] (.rmw .weak o (q.map id) w))) := by
  obtain ⟨out,row,part⟩ := Option.bind_eq_some_iff.mp at_
  have ev := v.index.own pos row part
  exact ⟨⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by simp [Exec.IsInit,ev],by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton.2 rfl⟩,
    by simpa using ev⟩

/-- Where a warp has come to the permit's line, its first lane has given the permit back. -/
theorem permit_made {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 1026) :
    ∃ e w, v.name e = .own (T (mma r 0)) (g 0) 2 0 ∧ Edits C.H (T (mma r 0)).1.val e ∧
      C.H.ev e = .own (T (mma r 0)) (T (mma r 0),g 0) 2 (.acc ⟨[.alloc (T (mma r 0)).1.val],.rmw .weak .relinquish none w⟩) := by
  obtain ⟨out,row,live,wait,said⟩ := first_row f here at_ permit_sites.1
  have lane : (T (mma r 0)).2.val % 32 = 0 := place_lane h u (mma r 0)
  rcases yielded v (real f _ row) (at_ 0) with ⟨⟨i,eq⟩,bad⟩|⟨mt,w,w',blk,eq⟩
  · rcases said with ok|ok
    · rw [ok] at bad; cases bad
    rw [eq] at ok; simp [Blocks,meetEv] at ok
  rw [ite_eq_left lane] at eq
  obtain ⟨e,pos⟩ := first_done f (here.reached 0) row (by rw [eq]; rfl) (fun y hy => by simp at hy; rw [hy]; rfl) wait
    (fun eq => gathered f permit_sites.2.2.2.2.2.1 (yields f) here at_ permit_sites.1 0 eq.symm) (j := 0) rfl
  obtain ⟨ed,ev⟩ := edit_of pos (by change ((C.runs (T (mma r 0)))[g 0]?).bind _ = _; rw [row,eq]; rfl)
  exact ⟨e,w,pos,ed,ev⟩

omit f in
include v in
/-- What a step's change leaves, from what it finds. -/
theorem left_by {m : Nat} {e : {e // C.D e}} {o : Upd} (ed : Edits C.H m e) (upd : C.H.upd? e = some o) :
    ∃ s, C.H.wv e = (o.eval (.tmem s)).getD (.tmem s) := by
  obtain ⟨z,O,_,base⟩ := word_object v m
  obtain ⟨y,l,o',_,which,_,_,upd',value⟩ := from_source (v := v) O ed
  obtain ⟨s,hs⟩ := holds_state (v := v) O base which
  obtain rfl := Option.some.inj (upd.symm.trans upd')
  exact ⟨s,value s hs⟩

/-- After the last visit an MMA warp comes to the permit's line together. -/
theorem permit_line (s : Start f (f.stream.extra+1)) (r : Fin 4) :
    ∃ g : Fin 32 → Nat, Level f r 0 g ∧ ∀ l, S(mma r l,g l).pc = 1026 := by
  exact lined f (s.mmas r) (fun l => (tail_image f s r l).2.1) permit_sites.2.2.1 permit_sites.2.2.2.1 permit_sites.2.2.2.2.1

/-- **No lane is held at the permit.** -/
theorem permits (s : Start f (f.stream.extra+1)) : Meets f 1026 := by
  intro r l pc wait
  exfalso
  obtain ⟨g,here,at_⟩ := permit_line f s r
  have eq := alone f here at_ Cells.quits_once (Cells.onward 1026 (by decide)) wait pc
  have row := List.getElem?_eq_getElem (C.record wait)
  have free := gathered f permit_sites.2.2.2.2.2.1 (yields f) here at_ permit_sites.1 l eq.symm
  have blocks := C.blocks wait row
  rcases yielded v (real f _ row) pc with ⟨⟨i,bad⟩,_⟩|⟨mt,w,w',blk,shape⟩
  · rw [bad] at blocks; simp [Blocks,meetEv] at blocks
  have own := congrArg StepOut.own shape
  obtain ⟨b,st,pause,ev⟩ := peer_wait f wait free row own (by simp [Op.blocks])
  obtain ⟨g',here',at''⟩ := permit_line f s (across r)
  obtain ⟨e,x,_,ed,ev'⟩ := permit_made f here' at''
  rw [mate_place r l 0] at ev
  obtain ⟨s',value⟩ := left_by (v := v) ed (o := .relinquish) (by rw [Exec.upd?,Exec.acc?,ev']; rfl)
  refine answered (v := v) pause ev ed (P := fun s => s.cap = 0) ⟨_,value,rfl⟩ (fun o made s zero => ?_)
    (fun s zero => by simp [Cond.eval,zero])
  obtain ⟨s',one,two,_⟩ := kept_cap made s zero
  exact ⟨s',one,two⟩

variable (v u) in
/-- The register that holds the allocation's address holds 0 on the MMA warps' lines past its load. -/
def Zero : Prop := ∀ r l k, k ≤ (C.runs (T (mma r l))).length → 818 < S(mma r l,k).pc → S(mma r l,k).pc ≤ 1081 →
  S(mma r l,k).regs 683 = some 0

theorem frees_gather : Gathers v 1080 := by
  intro t k out row pc blocks
  obtain ⟨a,_,⟨⟨i,rfl⟩,_⟩|⟨mt,w,w',w'',cs,blk,_,rfl⟩⟩ := freed v (List.getElem?_eq_some_iff.mp row).1.le (real f _ row) pc
  · simp [Blocks,meetEv] at blocks
  exact ⟨_,_,_,rfl⟩

/-- Where a warp has come to the free's line, its first lane has freed the columns at 0. -/
theorem free_made (zero : Zero v u) {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 1080) :
    ∃ e w, Edits C.H (T (mma r 0)).1.val e ∧
      C.H.ev e = .own (T (mma r 0)) (T (mma r 0),g 0) 2 (.acc ⟨[.alloc (T (mma r 0)).1.val],.rmw .weak (.dealloc 0 16) none w⟩) := by
  obtain ⟨out,row,live,wait,said⟩ := first_row f here at_ permit_sites.2.1
  have lane : (T (mma r 0)).2.val % 32 = 0 := place_lane h u (mma r 0)
  obtain ⟨a,addr,⟨⟨i,eq⟩,bad⟩|⟨mt,w,w',w'',cs,blk,_,eq⟩⟩ := freed v live.le (real f _ row) (at_ 0)
  · rcases said with ok|ok
    · rw [ok] at bad; cases bad
    rw [eq] at ok; simp [Blocks,meetEv] at ok
  obtain rfl : a = 0 := Option.some.inj (addr.symm.trans (zero r 0 _ live.le (by rw [at_]; decide) (by rw [at_]; decide)))
  rw [ite_eq_left lane] at eq
  obtain ⟨e,pos⟩ := first_done f (here.reached 0) row (by rw [eq]; rfl) (fun y hy => by simp at hy; rcases hy with rfl|rfl <;> rfl) wait
    (fun eq => gathered f permit_sites.2.2.2.2.2.2.1 (frees_gather f) here at_ permit_sites.2.1 0 eq.symm) (j := 0) rfl
  obtain ⟨ed,ev⟩ := edit_of pos (by change ((C.runs (T (mma r 0)))[g 0]?).bind _ = _; rw [row,eq]; rfl)
  exact ⟨e,w,ed,ev⟩

include acc in
/-- **No lane is held at the free.** -/
theorem frees (s : Start f (f.stream.extra+1)) (zero : Zero v u) : Meets f 1080 := by
  intro r l pc wait
  exfalso
  have gates := to_free f acc s (permits f s)
  obtain ⟨g,here,at_⟩ := gates r
  have eq := alone f here at_ Leave.way.2.2.2.2.1 (Cells.onward 1080 (by decide)) wait pc
  have row := List.getElem?_eq_getElem (C.record wait)
  have free := gathered f permit_sites.2.2.2.2.2.2.1 (frees_gather f) here at_ permit_sites.2.1 l eq.symm
  have blocks := C.blocks wait row
  obtain ⟨a,addr,⟨⟨i,bad⟩,_⟩|⟨mt,w,w',w'',cs,blk,_,shape⟩⟩ := freed v (C.record wait).le (real f _ row) pc
  · rw [bad] at blocks; simp [Blocks,meetEv] at blocks
  obtain rfl : a = 0 := Option.some.inj (addr.symm.trans (zero r l _ (C.record wait).le (by rw [pc]; decide) (by rw [pc]; decide)))
  obtain ⟨b,st,pause,ev⟩ := peer_wait f wait free row (congrArg StepOut.own shape)
    (by intro y hy; simp at hy; rcases hy with rfl|rfl <;> rfl)
  rw [mate_place r l 0] at ev
  obtain ⟨g',here',at'⟩ := gates (across r)
  obtain ⟨e,x,ed,ev'⟩ := free_made f zero here' at'
  obtain ⟨g'',here'',at''⟩ := permit_line f s (across r)
  obtain ⟨q,y,_,eq',evq⟩ := permit_made f here'' at''
  have lt : g'' 0 < g' 0 := by
    by_contra! le
    have reach := (here''.reached 0).trans (f.cursor _).bound
    rcases le.eq_or_lt with e|less
    · have := at' 0; rw [e,at''] at this; cases this
    have := (v.run (T (mma (across r) 0))).past_head Cells.quits_once (by rw [at']; decide) less.le reach
    rw [at''] at this; exact lt_irrefl _ this
  have po := v.index.part.events.order evq ev' (.inl lt)
  obtain ⟨z,O,_,_⟩ := word_object v (T (mma (across r) 0)).1.val
  obtain ⟨s₀,left⟩ := left_by (v := v) eq' (o := .relinquish) (by rw [Exec.upd?,Exec.acc?,evq]; rfl)
  have keep : ∀ o, Made o → ∀ s : TmemState, s.cap = 0 → ∃ s', (o.eval (.tmem s)).getD (.tmem s) = .tmem s' ∧ s'.cap = 0 :=
    fun o made s zero => (kept_cap made s zero).imp fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨y',o,ey,le,_,_,upd,value⟩ := source_from (v := v) O eq' ed (fun same => by rw [same] at ev'; simpa using evq.symm.trans ev') (.inr po)
  obtain ⟨s₁,at₁,cap⟩ := onward (v := v) O eq' (P := fun s => s.cap = 0) ⟨_,left,rfl⟩ keep ey le
  obtain rfl : o = .dealloc 0 16 := Option.some.inj (upd.symm.trans (by rw [Exec.upd?,Exec.acc?,ev']; rfl))
  refine answered (v := v) pause ev ed (P := fun s => s.cap = 0 ∧ s.holds 0 16 = false) ?_ (fun o made s ⟨zero,no⟩ => ?_)
    (fun s ⟨_,no⟩ => by simp [Cond.eval,no])
  · rw [value s₁ at₁]
    by_cases held : s₁.holds 0 16
    · refine ⟨{s₁ with sizes := s₁.sizes.set 0 0},by simp [Upd.eval,held],cap,?_⟩
      simp only [TmemState.holds]
      cases s₁.sizes <;> simp
    exact ⟨s₁,by simp [Upd.eval,held],cap,by simpa using held⟩
  obtain ⟨s',one,two,three⟩ := kept_cap made s zero
  exact ⟨s',one,two,three no⟩

end Lachesis.Gemm.Moves
