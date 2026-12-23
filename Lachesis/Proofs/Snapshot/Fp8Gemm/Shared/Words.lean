import Proofs.Snapshot.Fp8Gemm.Grant.Only
import Proofs.Snapshot.Shared.Project.Counter
import Proofs.Snapshot.Shared.Project.MatrixInputs

/-! # How a step reaches the machine's own words

A barrier's word, a cluster round, a meeting, an allocator, a warpgroup's count and a pair's hand-over byte have no
address. An instruction reaches one only as its own word, alone: each such access is a step of that object, except at the
hand-over byte, where it is strong at cluster scope and made within the pair's cluster. No unit reaches any of them.
This holds of every instruction, so of every kernel. -/
namespace Lachesis.Project.Words
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s z : State} {r : StepOut Loc} {i : Instr Nat}

/-- The machine's words. -/
def word : Loc → Bool | .bar .. | .cround .. | .meet .. | .alloc _ | .wg .. => true | _ => false

/-- The steps of each kind of word: its updates and the conditions waited for there. -/
def fits : Loc → Op Empty .thread → Bool
  | .bar .., .rmw _ (.bar ..) .. | .bar .., .read _ (.wait (.past _)) _ => true
  | .cround .., .rmw _ .rendezvousArrive .. | .cround .., .read _ (.wait (.reached _)) _ => true
  | .meet .., .rmw _ .rendezvousArrive .. | .meet .., .read _ (.wait (.reached _)) _ => true
  | .alloc _, .rmw _ (.alloc ..) .. | .alloc _, .rmw _ (.dealloc ..) .. | .alloc _, .rmw _ .relinquish .. => true
  | .alloc _, .read _ (.wait .relinquished) _ | .alloc _, .read _ (.wait (.freed ..)) _ => true
  | .wg .., .rmw _ (.wg ..) .. => true
  | _, _ => false

theorem fits.object {l : Loc} {op : Op Empty .thread} (h : fits l op) : word l = true ∧ op.obj = true := by
  unfold fits at h
  split at h <;> first | exact ⟨rfl,rfl⟩ | cases h

/-- What a hand-over byte is for: a number is put there, and another waited for. -/
def Passed (op : Op Empty .thread) : Prop :=
  (∃ o n, op = .write o n) ∨ ∃ o c w sg n b v, op = .read o (.wait (.cmp c w sg n b)) v

/-- An access of a thread of cluster `q` that reaches a word reaches it alone, as a step of the object; one that reaches
a hand-over byte is strong within the cluster. -/
def Kept (K : Clusters) (q : Nat) (a : Access Loc Empty .thread) : Prop :=
  (∀ l ∈ a.fp, windowLoc l) ∨ (∃ l, a.fp = [l] ∧ fits l a.op) ∨
    ∃ u, a.fp = [.hand u] ∧ K.clu u = q ∧ a.op.scope? = some .cluster ∧ Passed a.op

/-- Every access of a record is kept. -/
structure Clean (K : Clusters) (q : Nat) (r : StepOut Loc) : Prop where
  own : ∀ st ∈ r.own, ∀ a, .acc a ∈ st → Kept K q a
  unit : ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, windowLoc l

/-- The environment without words. -/
private def strip (e : Env Nat Loc) : Env Nat Loc := { e with
  bar := fun _ => .heap 0 0, round := fun _ => .heap 0 0, alloc := none, wg := none, pair := none }

/-- The instructions that name a word, or a peer's place. -/
def names : Instr Nat → Bool
  | .bar .. | .cluArrive _ | .cluWait | .alloc .. | .dealloc .. | .relinquish | .setmaxnreg | .mma .. | .tcCp .. => true
  | _ => false

private theorem same (no : names i = false) (e : Env Nat Loc) (c : Lachesis.Choice i) :
    Instr.step (strip e) s i c = Instr.step e s i c := by
  cases i <;> try first | contradiction | rfl
  all_goals
    have val : TState.val (R := Nat) (strip e) = TState.val e := by funext s x; cases x <;> rfl
    simp only [Instr.step,iter,val,Cond.loop_congr val]
    rfl

variable {K : Clusters} {q : Nat}

theorem Kept.window {fp : List Loc} {op : Op Empty .thread} (h : ∀ l ∈ fp, windowLoc l) : Kept K q ⟨fp,op⟩ := .inl h
theorem Kept.object {l : Loc} {op : Op Empty .thread} (o : fits l op) : Kept K q ⟨[l],op⟩ := .inr (.inl ⟨l,rfl,o⟩)

/-- A meeting's instance. -/
def meeting : Loc → Bool | .meet .. => true | _ => false

theorem Kept.instance' {l : Loc} (h : meeting l) {op : Op Empty .thread} (o : ∀ c w n, fits (.meet c w n) op) : Kept K q ⟨[l],op⟩ := by
  cases l <;> first | exact .object (o _ _ _) | cases h

theorem sync {e : Env Nat Loc} (hm : ∀ n, meeting (e.meet n)) {x : Nat} {o : Bool} {mt : Meet} :
    ∀ st ∈ syncEvs e s x o mt, ∀ a, .acc a ∈ st → Kept K q a := by
  intro st hs a ha
  simp only [syncEvs,meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> simp at ha <;> subst ha <;> exact .instance' (hm _) fun _ _ _ => rfl

theorem unnamed (no : names i = false) (run : Took ((ℓ.prog d).env t) s i r z) : Clean K q r := by
  obtain ⟨c,step⟩ := run
  have fp := instr_fp ((same (s := s) no ((ℓ.prog d).env t) c).trans step)
  have hm : ∀ n, meeting ((strip ((ℓ.prog d).env t)).meet n) := fun _ => rfl
  have far {wr l} (p : Placed (strip ((ℓ.prog d).env t)) i wr l) : windowLoc l := by
    rcases p with ⟨_,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|he|he|⟨_,he,_⟩ <;> first | rfl | (exact located (ℓ := ℓ) (d := d) (t := t) loc) | cases he
  obtain ⟨unit,pre,mid,post,own,shape,before,after⟩ := fp
  have beside {sy la a} (b : Beside (strip ((ℓ.prog d).env t)) s i sy la (.acc a)) : Kept K q a := by
    obtain ⟨fp,op⟩ := a
    rcases b with b|⟨_,_,rfl,⟨_,_,rfl⟩|⟨_,_,_,rfl⟩⟩
    · exact .window fun l hl => far (b l hl)
    · exact .instance' (hm _) fun _ _ _ => rfl
    exact .instance' (hm _) fun _ _ _ => rfl
  refine ⟨fun st hs a ha => ?_,fun u hu a ha l hl => far (unit u hu a ha l hl)⟩
  rw [own,List.mem_append,List.mem_append] at hs
  rcases hs with (hs|hs)|hs
  · exact beside (before st hs _ ha)
  · rcases shape with rfl|⟨_,_,_,rfl⟩
    · cases hs
    exact sync hm st hs a ha
  exact beside (after st hs _ ha)

theorem met {e : Env Nat Loc} (hm : ∀ n, meeting (e.meet n)) {x : Nat} {o : Bool} {mt : Meet} {rest : List (List (Ev Loc))}
    {s' : Option State} {ok : Bool} (step : meetStep e s i x o mt rest s' ok = some (r,z))
    (hr : ∀ st ∈ rest, ∀ a, .acc a ∈ st → Kept K q a) : Clean K q r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step <;> cases step <;> refine ⟨fun st hs a ha => ?_,fun _ h => by cases h⟩
  · rcases List.mem_append.mp hs with hs|hs
    · exact sync hm st hs a ha
    exact hr st hs a ha
  cases List.mem_singleton.mp hs
  simp [meetEv] at ha

theorem Kept.one {x : Access Loc Empty .thread} (h : Kept K q x) : ∀ st ∈ [[Ev.acc x]], ∀ a, .acc a ∈ st → Kept K q a := by
  intro st hs a ha
  cases List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact h

/-- A side names a location of the kind it is given: another CTA of a pair has cells for cells and its allocator for the
allocator. -/
theorem Side.map {ss : List (Side Loc)} (hs : ((ℓ.prog d).env t).sides = some ss) {x : Side Loc} (hx : x ∈ ss) {l l' : Loc} {p : Loc → Bool}
    (closed : ∀ {a b}, (pairOf ℓ.clusters t.1).peer a = some b → p a → p b) (h : p l) (map : x.tm l = some l') : p l' := by
  unfold Env.sides at hs
  split at hs
  · cases hs
    cases List.mem_singleton.mp hx
    cases Option.some.inj map
    exact h
  rename_i y pair
  have peer : y.peer l = some l' → p l' := by
    change (if d.paired then some _ else none) = some y at pair
    split at pair <;> cases pair
    exact fun eq => closed eq h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
  obtain ⟨_,_,rfl⟩ := hs
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> dsimp only at map <;> split at map <;>
    first | exact peer map | (cases Option.some.inj map; exact h)

theorem peer_cases {K : Clusters} {c : Nat} {a b : Loc} (h : (pairOf K c).peer a = some b) :
    (∃ c r k c' , a = .cell c r k ∧ b = .cell c' r k) ∨ ∃ c c', a = .alloc c ∧ b = .alloc c' := by
  cases a <;> simp [pairOf] at h
  · obtain ⟨_,_,rfl⟩ := h; exact .inr ⟨_,_,rfl,rfl⟩
  obtain ⟨_,_,rfl⟩ := h; exact .inl ⟨_,_,_,_,rfl,rfl⟩

/-- A Tensor Memory cell. -/
def tensorLoc (l : Loc) : Bool := l matches .cell ..

theorem tensor_window {l : Loc} (h : tensorLoc l) : windowLoc l := by cases l <;> first | rfl | cases h

theorem Side.cell {ss : List (Side Loc)} (hs : ((ℓ.prog d).env t).sides = some ss) {x : Side Loc} (hx : x ∈ ss) {l l' : Loc}
    (h : tensorLoc l) (map : x.tm l = some l') : tensorLoc l' :=
  Side.map hs hx (fun eq h => by rcases peer_cases eq with ⟨_,_,_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> first | rfl | cases h) h map

/-- An allocator. -/
def taker : Loc → Bool | .alloc _ => true | _ => false

theorem Side.taker {ss : List (Side Loc)} (hs : ((ℓ.prog d).env t).sides = some ss) {x : Side Loc} (hx : x ∈ ss) {l l' : Loc}
    (h : taker l) (map : x.tm l = some l') : Words.taker l' :=
  Side.map hs hx (fun eq h => by rcases peer_cases eq with ⟨_,_,_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;> first | rfl | cases h) h map

/-- An address of Tensor Memory names a cell. -/
theorem tensor_located {k n : Nat} {l : Loc} (h : ((ℓ.prog d).env t).locate (.sp .tmem) k n = some l) : tensorLoc l := by
  change ℓ.locate d t.1 t.2 (.sp .tmem) k n = _ at h
  have var (h : (d.vars ℓ.dyn).locateIn ℓ.clusters t.1 t.2 (.sp .tmem) k n = some l) : tensorLoc l := by
    simp only [Vars.locateIn] at h
    split at h <;> cases h
    rfl
  simp only [KLaunch.locate] at h
  exact var h

theorem all_cells {k : Nat} {ns : List Nat} {ls : List Loc}
    (h : ns.mapM (((ℓ.prog d).env t).locate (.sp .tmem) k) = some ls) : ∀ l ∈ ls, tensorLoc l := fun _ hl =>
  have ⟨_,_,eq⟩ := mapM_mem h _ hl
  tensor_located eq

theorem all_located {w : Win} {k : Nat} {ns : List Nat} {ls : List Loc}
    (h : ns.mapM (((ℓ.prog d).env t).locate w k) = some ls) : ∀ l ∈ ls, windowLoc l := fun _ hl =>
  have ⟨_,_,eq⟩ := mapM_mem h _ hl
  located (ℓ := ℓ) (d := d) (t := t) eq

theorem all_bytes {w : Win} {al k n : Nat} {ls : List Loc} (h : ((ℓ.prog d).env t).bytes w al k n = some ls) :
    ∀ l ∈ ls, windowLoc l := fun _ hl =>
  have ⟨_,eq⟩ := Tensor.of_bytes h hl
  located (ℓ := ℓ) (d := d) (t := t) eq

theorem all_sides {ss : List (Side Loc)} (hs : ((ℓ.prog d).env t).sides = some ss) {x : Side Loc} (hx : x ∈ ss) {ls ls' : List Loc}
    (h : ∀ l ∈ ls, tensorLoc l) (map : ls.mapM x.tm = some ls') : ∀ l ∈ ls', tensorLoc l := fun _ hl =>
  have ⟨l,m,eq⟩ := mapM_mem map _ hl
  Side.cell hs hx (h l m) eq

local notation "Eₜ" => Prog.env (ℓ.prog d) t

theorem cells {x : Mma} {ss : List (Side Loc)} (hs : (Eₜ).sides = some ss) {y : Side Loc} (hy : y ∈ ss) {k q : Nat} {ls : List Loc}
    (h : (Eₜ).mmaCells x y.tm k q = some ls) : ∀ l ∈ ls, tensorLoc l := by
  intro l hl
  obtain ⟨_,_,eq⟩ := mapM_mem h _ hl
  obtain ⟨_,loc,map⟩ := Option.bind_eq_some_iff.mp eq
  exact Side.cell hs hy (tensor_located loc) map

/-- What a multiply reads: addressed bytes, named by its descriptors, or cells, by its registers or as the accumulator. -/
def Feed (p : List Loc × AsyncOperand) : Prop :=
  (p.2 = .src ∧ ∀ l ∈ p.1, windowLoc l) ∨ (p.2 = .tmem ∨ p.2 = .acc) ∧ ∀ l ∈ p.1, tensorLoc l

theorem reads {x : Mma} {ss : List (Side Loc)} (hs : (Eₜ).sides = some ss) {q : Nat} {rd : List (List Loc × AsyncOperand)}
    (h : (Eₜ).mmaReads x ss q = some rd) : ∀ p ∈ rd, Feed p := by
  obtain ⟨y,A,Bs,acc,fs,hy,rfl,hA,hB,hC,_,hF⟩ := matrixReads h
  have iny : y ∈ ss := List.mem_of_getElem? hy
  have shared {c : Side Loc} {a m : Nat} {tr : Bool} {fp : List Loc} (rows : MatrixRows Eₜ x.kind c a tr m fp) : Feed (fp,.src) :=
    .inl ⟨rfl,fun _ hl => have ⟨_,_,_,_,loc⟩ := rows.reach hl; located (ℓ := ℓ) (d := d) (t := t) loc⟩
  have tensor {fp : List Loc} (cells : MatrixCells Eₜ y fp) : ∀ l ∈ fp, tensorLoc l :=
    have ⟨_,_,first,map⟩ := cells; all_sides hs iny (all_cells first) map
  intro p hp
  simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at hp
  rcases hp with rfl|(⟨B,hp,rfl⟩|hp)|hp
  · rcases hA with ⟨_,op,cells⟩|⟨_,op,rows⟩
    · exact .inr ⟨.inl op,tensor cells⟩
    have := shared rows
    rwa [← op] at this
  · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hp
    exact shared ((List.forall₂_iff_get.mp hB).2 k (by rw [(List.forall₂_iff_get.mp hB).1]; exact hk) hk)
  · rcases hC with ⟨_,rfl⟩|⟨_,ds,eq,rfl⟩
    · cases hp
    split at hp
    · cases hp
    cases List.mem_singleton.mp hp
    exact .inr ⟨.inr rfl,cells hs iny eq⟩
  exact .inr ⟨.inl (hF p hp).1,tensor (hF p hp).2⟩

theorem issues {us : List (List (Access Loc Nat .unit))} {c : AsyncOp}
    (h : ∀ u ∈ us, ∀ a ∈ u, ∀ l ∈ a.fp, windowLoc l) : Clean K q ⟨[us.map fun _ => .issue c],us⟩ := by
  refine ⟨fun st hs a ha => ?_,h⟩
  cases List.mem_singleton.mp hs
  obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
  cases eq

/-- A multiply's record: a unit for each CTA it spans, which reads addressed bytes by its descriptors, or touches cells. -/
theorem multiplies {kd : MmaKind} {dst a b' i en : Src Nat} {o : Nat} {aT : Option Nat} {ms : List (Src Nat)}
    {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} (run : Took Eₜ s (.mma kd dst o a aT b' i ms sc en) r z) :
    ∃ into dims us, r = ⟨[us.map fun _ => .issue (.mma into dims)],us⟩ ∧ ∀ u ∈ us, ∀ x ∈ u,
      ((∀ l ∈ x.fp, windowLoc l) ∧ ∃ v, x.op = .read .weak (.feed .src) v) ∨
        (∀ l ∈ x.fp, tensorLoc l) ∧ ((∃ o v, (o = .tmem ∨ o = .acc) ∧ x.op = .read .weak (.feed o) v) ∨ ∃ v, x.op = .write .weak v) := by
  obtain ⟨c,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨x,_,ss,hss,_,_,f,_,us,hus,rfl,_⟩ := step
  refine ⟨_,_,us,rfl,fun u hu a ha => ?_⟩
  obtain ⟨⟨q,vs,ws⟩,_,hu⟩ := mapM_mem hus _ hu
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hu
  obtain ⟨rs,hrs,y,hy,ds,hds,_,_,rfl⟩ := hu
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨⟨⟨fp,op⟩,_⟩,mem,rfl⟩ := List.mem_map.mp ha
    rcases reads hss hrs _ (List.of_mem_zip mem).1 with ⟨src,all⟩|⟨kind,all⟩
    · cases src; exact .inl ⟨all,_,rfl⟩
    exact .inr ⟨all,.inl ⟨_,_,kind,rfl⟩⟩
  split at ha
  · cases ha
  cases List.mem_singleton.mp ha
  exact .inr ⟨cells hss (List.mem_of_getElem? hy) hds,.inr ⟨_,rfl⟩⟩

theorem multiply {kd : MmaKind} {dst a b' i en : Src Nat} {o : Nat} {aT : Option Nat} {ms : List (Src Nat)}
    {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} (run : Took Eₜ s (.mma kd dst o a aT b' i ms sc en) r z) :
    ∃ into dims us, r = ⟨[us.map fun _ => .issue (.mma into dims)],us⟩ ∧
      (∀ u ∈ us, ∀ x ∈ u, x.op.writes = false → (∃ l ∈ x.fp, tensorLoc l = false) → ∃ v, x.op = .read .weak (.feed .src) v) ∧
      ∀ u ∈ us, ∀ x ∈ u, ∀ l ∈ x.fp, windowLoc l := by
  obtain ⟨_,_,us,rfl,each⟩ := multiplies run
  refine ⟨_,_,us,rfl,fun u hu x hx _ ⟨l,hl,no⟩ => ?_,fun u hu x hx l hl => ?_⟩
  · rcases each u hu x hx with ⟨_,shape⟩|⟨all,_⟩
    · exact shape
    rw [all l hl] at no; cases no
  rcases each u hu x hx with ⟨all,_⟩|⟨all,_⟩
  · exact all l hl
  exact tensor_window (all l hl)

theorem peers {la : Loc} (hl : la = .alloc t.1) {blk : Bool} {c : Cond} {w : Val} (o : ∀ u, fits (.alloc u) (.read .weak (.wait c) w)) :
    ∀ st ∈ (Eₜ).peerWait la blk c w, ∀ a, .acc a ∈ st → Kept K q a := by
  intro st hs
  unfold Env.peerWait at hs
  split at hs
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,pair,peer⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp hp)
    change (if d.paired then some _ else none) = some y at pair
    split at pair <;> cases pair
    subst la
    simp only [pairOf,Option.map_eq_some_iff] at peer
    obtain ⟨_,_,rfl⟩ := peer
    exact Kept.one (.object (o _)) _ (List.mem_singleton_self _)
  cases hs

theorem hand (tiles : ℓ.clusters.Tiles) {f : Loc → Ev Loc} (hf : ∀ l, ∃ op, f l = .acc ⟨[l],op⟩ ∧ op.scope? = some .cluster ∧ Passed op) :
    ∀ st ∈ (Eₜ).pair.toList.map (fun p => [f p.hand]), ∀ a, .acc a ∈ st → Kept ℓ.clusters (ℓ.clusters.clu t.1) a := by
  intro st hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have pair := Option.mem_toList.mp hp
  change (if d.paired then some _ else none) = some p at pair
  split at pair <;> cases pair
  obtain ⟨op,eq,o⟩ := hf (pairOf ℓ.clusters t.1).hand
  rw [eq]
  exact Kept.one (.inr (.inr ⟨_,rfl,(Clusters.cta_spec tiles t.1.isLt ((Nat.sub_le _ _).trans_lt (Clusters.rank_lt tiles _))).2.2,o⟩)) _ (List.mem_singleton_self _)

theorem tensor {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))}
    (step : tcStep Eₜ s i x mt rest after = some (r,z)) (h : ∀ m, rest () = some m → ∀ st ∈ m, ∀ a, .acc a ∈ st → Kept K q a)
    (h' : ∀ st ∈ after, ∀ a, .acc a ∈ st → Kept K q a) : Clean K q r := by
  obtain ⟨m,hm,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
  · refine ⟨fun st hs => (List.mem_append.mp hs).elim (sync (fun _ => rfl) st) fun hs => (List.mem_append.mp hs).elim (fun hs => ?_) (h' st),
      fun _ h => by cases h⟩
    split at hm
    · exact h m hm st hs
    cases Option.some.inj hm
    cases hs
  refine ⟨fun st hs a ha => ?_,fun _ h => by cases h⟩
  cases List.mem_singleton.mp hs
  simp [meetEv] at ha

theorem Kept.pair {x y : Access Loc Empty .thread} (hx : Kept K q x) (hy : Kept K q y) :
    ∀ st ∈ [[Ev.acc x,.acc y]], ∀ a, .acc a ∈ st → Kept K q a := by
  intro st hs a ha
  cases List.mem_singleton.mp hs
  simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at ha
  rcases ha with rfl|rfl <;> assumption

/-- **Every record is clean.** -/
theorem clean (tiles : ℓ.clusters.Tiles) (run : Took Eₜ s i r z) : Clean ℓ.clusters (ℓ.clusters.clu t.1) r := by
  cases no : names i with
  | false => exact unnamed no run
  | true =>
  obtain ⟨c,step⟩ := run
  cases i <;> try contradiction
  case bar b n f =>
    obtain ⟨mt,u,v⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,step⟩ := step
    have two {id : BarId} {k x n w wait st} (hs : st ∈ barEvs ((Eₜ).bar id) k x n w wait u v) :
        ∀ a, .acc a ∈ st → Kept ℓ.clusters (ℓ.clusters.clu t.1) a := by
      unfold barEvs at hs
      rcases List.mem_append.mp hs with hs|hs
      · exact Kept.one (.object rfl) st hs
      split at hs
      · exact Kept.one (.object rfl) st hs
      cases hs
    split at step
    · obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
      exact met (e := Eₜ) (fun _ => rfl) step fun st hs => two hs
    exact met (e := Eₜ) (fun _ => rfl) step fun st hs => two hs
  case cluArrive o =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    exact met (e := Eₜ) (fun _ => rfl) step (Kept.one (.object rfl))
  case cluWait =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    exact met (e := Eₜ) (fun _ => rfl) step (Kept.one (.object rfl))
  case setmaxnreg =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨l,hl,step⟩ := step
    obtain rfl : Loc.wg t.1 (t.2/128) = l := Option.some.inj hl
    exact met (e := Eₜ) (fun _ => rfl) step (Kept.one (.object rfl))
  case relinquish =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨l,hl,step⟩ := step
    obtain rfl : Loc.alloc t.1 = l := Option.some.inj hl
    refine tensor step (fun m hm => ?_) (peers rfl fun _ => rfl)
    cases Option.some.inj hm
    exact Kept.one (.object rfl)
  case dealloc x n =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,l,hl,step⟩ := step
    obtain rfl : Loc.alloc t.1 = l := Option.some.inj hl
    refine tensor step (fun m hm => ?_) (peers rfl fun _ => rfl)
    obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp hm
    cases Option.some.inj hm
    exact Kept.pair (.object rfl) (.window (all_located hcs))
  case alloc x n =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,l,hl,_,_,ld,hld,ss,hss,step⟩ := step
    obtain rfl : Loc.alloc t.1 = l := Option.some.inj hl
    have mine (n : Nat) : ∀ st ∈ [[Ev.acc ⟨ld,.write .weak n⟩]], ∀ a, .acc a ∈ st → Kept ℓ.clusters (ℓ.clusters.clu t.1) a :=
      Kept.one (.window (all_bytes hld))
    have look {c w sg m b} {n : Nat} (l : Loc) : ∃ op : Op Empty .thread,
        Ev.acc ⟨[l],.read (.strong .relaxed .cluster) (.wait (.cmp c w sg m b)) (.num n)⟩ = .acc ⟨[l],op⟩ ∧
        op.scope? = some .cluster ∧ Passed op := ⟨_,rfl,rfl,.inr ⟨_,_,_,_,_,_,_,rfl⟩⟩
    have put {n : Nat} (l : Loc) : ∃ op : Op Empty .thread, Ev.acc ⟨[l],.write (.strong .relaxed .cluster) n⟩ = .acc ⟨[l],op⟩ ∧
        op.scope? = some .cluster ∧ Passed op := ⟨_,rfl,rfl,.inl ⟨_,_,rfl⟩⟩
    refine tensor step (fun m hm st hs => ?_) (Kept.one (.object rfl))
    split at hm
    · cases Option.some.inj hm
      simp only [List.mem_append] at hs
      rcases hs with ((hs|hs)|hs)|hs
      · exact hand tiles look st hs
      · exact mine _ st hs
      · exact hand tiles put st hs
      exact Kept.one (.object rfl) st hs
    obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨ls,hls,hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨cs,hcs,hm⟩ := Option.bind_eq_some_iff.mp hm
    cases Option.some.inj hm
    simp only [List.mem_append] at hs
    rcases hs with (((((hs|hs)|hs)|hs)|hs)|hs)|hs
    · obtain ⟨⟨l,y⟩,mem,rfl⟩ := List.mem_map.mp hs
      obtain ⟨x,hx,eq⟩ := mapM_mem hls _ (List.of_mem_zip mem).1
      have := Side.taker hss hx rfl eq
      cases l <;> first | exact Kept.one (.object rfl) _ (List.mem_singleton_self _) | cases this
    · refine Kept.one (.window fun l hl => ?_) st hs
      obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp hl
      obtain ⟨x,hx,eq⟩ := mapM_mem hcs _ hc
      obtain ⟨ls,span,map⟩ := Option.bind_eq_some_iff.mp eq
      exact tensor_window (all_sides hss hx (all_cells span) map l hl)
    · exact hand tiles look st hs
    · exact hand tiles put st hs
    · exact mine _ st hs
    · split at hs
      · exact hand tiles look st hs
      cases hs
    exact Kept.one (.object rfl) st hs
  case mma =>
    obtain ⟨_,_,_,rfl,_,all⟩ := multiply ⟨c,step⟩
    exact issues all
  case tcCp sh dst o sd =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,dc,_,ss,hss,_,_,us,hus,rfl,_⟩ := step
    refine issues fun u hu a ha => ?_
    obtain ⟨⟨⟨y,q⟩,v⟩,mem,hu⟩ := mapM_mem hus _ hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Option.map_eq_some_iff] at hu
    obtain ⟨_,⟨lss,hls,rfl⟩,_,first,_,hcs,rfl⟩ := hu
    have iny : y ∈ ss := by
      obtain ⟨_,m,h⟩ := List.mem_flatMap.mp (List.of_mem_zip mem).1
      obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      cases eq
      exact m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · intro l hl
      obtain ⟨ls,m,hl⟩ := List.mem_flatten.mp hl
      obtain ⟨_,_,eq⟩ := mapM_mem hls _ m
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
      exact all_bytes eq l hl
    exact fun l hl => tensor_window (all_sides hss iny (all_cells first) hcs l hl)

section
variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs G) (tiles : ℓ.clusters.Tiles)
include hr hx tiles

/-- An access of a machine's word is a thread's own, and kept. -/
theorem reached {e : E} {l : Loc} (far : windowLoc l = false) (mem : G.IsMemOp e) (ni : ¬G.IsInit e) (at_ : G.In e l) :
    ∃ t r k op, G.ev e = .own t r k (.acc ⟨[l],op⟩) ∧ Kept ℓ.clusters (ℓ.clusters.clu t.1) ⟨[l],op⟩ := by
  have ⟨name,_,_,hn,_⟩ := hx
  have all {t : Fin ℓ.nctas × Fin ℓ.nthreads} {k : Nat} {r : StepOut Loc} (row : (runs t)[k]? = some r) :
      Clean ℓ.clusters (ℓ.clusters.clu t.1) r := by
    obtain ⟨s,z,valid⟩ := Warp.valid_at (hr.1 t).choose_spec row
    unfold Valid at valid
    split at valid
    · rcases post_of_step valid with ⟨_,c,step⟩|⟨_,rfl,_⟩
      · exact clean tiles ⟨c,step⟩
      exact ⟨(by rintro _ h; cases h),(by rintro _ h; cases h)⟩
    contradiction
  cases he : G.ev e with
  | init u v => exact (ni ⟨u,v,he⟩).elim
  | unit u y =>
    obtain ⟨t,i,m,j,r,o,_,row,ha,_,eq⟩ := Prog.unit_name hn he
    obtain ⟨us,hu,ha⟩ := Option.bind_eq_some_iff.mp ha
    have same : y.fp = o.fp := congrArg Access.fp eq
    simp only [Exec.In,Exec.fp,he,same] at at_
    have := (all row).unit us (List.mem_of_getElem? hu) o (List.mem_of_getElem? ha) l at_
    rw [far] at this
    contradiction
  | own t rec k x =>
    obtain ⟨n,j,_,_,h⟩ := Prog.own_name hn he
    simp only [ownAt,Option.bind_eq_some_iff] at h
    obtain ⟨r,row,S,hs,ha⟩ := h
    cases x with
    | acc y =>
      simp only [Exec.In,Exec.fp,he,Ev.fp] at at_
      have kept := (all row).own S (List.mem_of_getElem? hs) y (List.mem_of_getElem? ha)
      obtain ⟨fp,op⟩ := y
      have alone : fp = [l] := by
        rcases kept with h|⟨l',h,_⟩|⟨u,h,_⟩
        · have := h l at_
          rw [far] at this
          contradiction
        all_goals
          change fp = _ at h
          subst h
          rw [List.mem_singleton.mp at_]
      subst alone
      exact ⟨t,rec,k,op,rfl,kept⟩
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,he] at mem

/-- **No word of the machine is raced for, and none is read before it has a value.** -/
theorem settled (good : G.Admitted) {l : Loc} (far : windowLoc l = false) :
    ¬G.RaceAt l ∧ ∀ {w r}, G.rf w l r → G.obj r = false → G.wv w ≠ .leftover := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,no,_⟩
    obtain ⟨t,r,k,op,ex,kx⟩ := reached hr hx tiles far (.inr wx) nx ax
    obtain ⟨t',r',k',op',ey,ky⟩ := reached hr hx tiles far my ny ay
    apply no
    have cx := hx.own_cta ex
    have cy := hx.own_cta ey
    have ⟨_,_,_,_,_,_,clu,_⟩ := hx
    rcases kx with h|⟨m,eq,fx⟩|⟨u,eq,qx,sx,_⟩
    · have := h l (List.mem_singleton_self l)
      rw [far] at this; contradiction
    all_goals cases eq
    all_goals rcases ky with h|⟨m',eq,fy⟩|⟨u',eq,qy,sy,_⟩
    all_goals first
      | (have := h _ (List.mem_singleton_self _); rw [far] at this; contradiction)
      | cases eq
    · exact Exec.AtomicWith.of_obj ex ey (fits.object fx).2 (fits.object fy).2
    · cases fx
    · cases fy
    refine (Exec.MorallyStrong.of_acc ex ey (.inr ?_)).atomic
    have same : G.cluOf x = G.cluOf y := by
      rw [Exec.cluOf,Exec.cluOf,cx,cy,clu]
      exact qx.symm.trans qy
    have at_ {e t r k op} (he : G.ev e = .own t r k (.acc ⟨[.hand u],op⟩)) (o : op.scope? = some .cluster) : G.scope? e = some .cluster := by
      simp [Exec.scope?,Exec.acc?,he,o]
    constructor <;> unfold Exec.ScopeIncludes
    · rw [at_ ex sx]; exact same
    rw [at_ ey sy]; exact same.symm
  intro w r rf data left
  obtain ⟨ww,rr,aw,ar⟩ := good.wf.rf_wf _ _ _ rf
  obtain ⟨t,rec,k,op,er,kr⟩ := reached hr hx tiles far (.inl rr) (by rintro ⟨_,_,e⟩; simp [Exec.Reads,Exec.acc?,e] at rr) ar
  rcases kr with h|⟨_,_,o⟩|⟨u,eq,_⟩
  · have := h l (List.mem_singleton_self l)
    rw [far] at this; contradiction
  · simp [Exec.obj,Exec.acc?,er,(fits.object o).2] at data
  cases eq
  by_cases first : G.IsInit w
  · obtain ⟨l',v,e⟩ := first
    simp only [Exec.In,Exec.fp,e,List.mem_singleton] at aw
    subst l'
    have value := hx.initial_value e
    subst value
    rw [Exec.wv,e] at left
    cases left
  obtain ⟨_,_,_,op',ew,kw⟩ := reached hr hx tiles far (.inr ww) first aw
  rcases kw with h|⟨_,eq,o⟩|⟨_,_,_,_,write⟩
  · have := h _ (List.mem_singleton_self _)
    rw [far] at this; contradiction
  · cases eq; cases o
  obtain ⟨o,n,rfl⟩ := write.resolve_right (by
    rintro ⟨_,_,_,_,_,_,_,rfl⟩
    simp [Exec.Writes,ew,Exec.acc?,Op.writes,Op.mapR] at ww)
  simp [Exec.wv,Exec.acc?,ew,Op.mapR] at left
end

end Lachesis.Project.Words
