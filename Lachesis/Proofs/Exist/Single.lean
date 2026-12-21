import Proofs.Exist.SingleProduct

/-!
# Replaying an independent instruction

A completion signal is itself an RMW. Choose its value after the copy,
and after any fill, even where the address of the signal aliases data.
A cancellation request writes the failure response of this program.
-/

namespace Lachesis.Exist.Single

open Front

variable {L : Type} [DecidableEq L] {d : L → Space} {M : Mem L}
  {R : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {r : StepOut L} {fail : Nat}

theorem cancel {a mb cm answer ws}
    (h : Instr.step env s (.tryCancel a mb cm) (answer,ws) = some (r,z)) :
    ∃ choice, Accepted d M fail s (Instr.step env s (.tryCancel a mb cm) choice) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨addr,ha,m,hm',_,hlen,_,hu,_⟩ := h
  let g := fun (x : (Win × (Nat → Option Nat)) × Val) => do
    let la ← env.bytes x.1.1 16 16 (← x.1.2 addr)
    let lm ← env.bytes x.1.1 8 8 (← x.1.2 m)
    pure ([⟨la,.write .weak fail⟩, .signal lm (.mb 0 (-16)) x.2] : List (Access L Nat .unit))
  obtain ⟨ws',us',hl,hu',hs⟩ := destinations (d := d) (M := M) hlen hu g (by
    rintro ⟨w,ad⟩ _ u bs hb N
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨_,hx,la,hd,_,hy,lm,hs,rfl⟩ := hb
    obtain ⟨v,hv⟩ := Mem.read_exists d (N.put la (.num fail)) lm
    refine ⟨v,?_⟩
    simp only [g,hx,hy,hd,hs,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq,exists_eq_left']
    exact ⟨okWrite rfl rfl,okRead hv rfl rfl,trivial⟩)
  have hg := (Option.guard_eq_some' ()).mpr hl
  refine ⟨(fail,ws'),?_⟩
  simp only [g,Option.bind_eq_bind,Option.pure_def] at hu'
  simp only [Instr.step,ha,hm',hg,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  refine ⟨issues hs,rfl,rfl,by simp,?_⟩
  intro n hn
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
  obtain ⟨_,_,he⟩ := List.mem_map.mp hn
  cases he
  rfl

set_option maxHeartbeats 1300000 in
/-- `hm`: the copy reads no map in memory, its map, if a tile's, being one the launch places (`Env.tmap`). -/
theorem bulk {dw sw dst src sz mb cm g vm vs}
    (h : Instr.step env s (.cpBulk dw sw dst src sz mb cm g) (vm,vs) = some (r,z)) (hm : vm = none) :
    ∃ choice, Accepted d M fail s (Instr.step env s (.cpBulk dw sw dst src sz mb cm g) choice) := by
  subst hm
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def,Option.bind_none,Option.map_none,Option.isSome_none,Option.orElse_eq_orElse,
    Option.orElse_eq_or,Option.or_none] at h
  obtain ⟨addr,hd,_,hs,m,hmb,_,hx,_,h1,_,h2,lm,hlm,_,hl0,_,hc,ls,hls,_,hcm,_,hlen,_,hu,_⟩ := h
  cases lm
  case some => cases hl0
  simp only [hc,Option.isSome_some,ite_true,Option.bind_none,Option.toList_none,List.nil_append,
    List.length_nil] at hu
  obtain ⟨vs',us',hl,hu',hscan⟩ := destinations (d := d) (M := M) hlen hu (choose := by
    rintro ⟨w,ad⟩ _ ⟨_,_⟩ bs hb N
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨ld,hld,lf,hlf,_,hg,rfl⟩ := hb
    obtain ⟨v,hv⟩ := Mem.read_exists d N ls
    cases m with
    | none =>
      refine ⟨(v,.num 0),?_⟩
      simp only [hld,hlf,Option.mapM_none,Option.pure_def,Option.bind_some,Option.some.injEq,
        exists_eq_left',Option.toList_none,List.append_nil]
      split
      · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩
      · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩
    | some m =>
      simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff,
        Option.bind_eq_some_iff] at hg
      obtain ⟨_,⟨_,ha,hg⟩,rfl⟩ := hg
      simp only [hld,hlf,Option.bind_some,Option.mapM_some,ha,Option.map_eq_map]
      cases g <;> simp only [Bool.false_eq_true,ite_true,ite_false,Option.bind_some] at hg ⊢
      all_goals
        simp only [Option.bind_eq_some_iff,Option.some.injEq] at hg
        try
          obtain ⟨_,hp,_,hq,_,hr,hg⟩ := hg
          simp only [hp,hq,hr,Option.bind_some]
        obtain ⟨lm,hlm,rfl⟩ := hg
        by_cases h : lf.isEmpty
        · obtain ⟨u,hu⟩ := Mem.read_exists d (N.put ld v) lm
          refine ⟨(v,u),?_⟩
          simp only [hlm,Option.bind_some,Option.map_some,Option.some.injEq,exists_eq_left',h,
            ite_true,Option.toList_some,List.append_nil]
          exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okRead hu rfl rfl,trivial⟩
        · obtain ⟨u,hu⟩ := Mem.read_exists d ((N.put ld v).put lf (.num 0)) lm
          refine ⟨(v,u),?_⟩
          simp only [hlm,Option.bind_some,Option.map_some,Option.some.injEq,exists_eq_left',h,Option.toList_some]
          exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,okRead hu rfl rfl,trivial⟩)
  have g1 := (Option.guard_eq_some' ()).mpr h1
  have g2 := (Option.guard_eq_some' ()).mpr h2
  have gl := (Option.guard_eq_some' ()).mpr hl
  refine ⟨(none,vs'),?_⟩
  simp only [Option.bind_some] at hu'
  cases sz
  all_goals
    try simp only [eq_self] at g2
    simp only [Instr.step,hd,hs,hmb,hx,g1,g2,hlm,hc,hls,hcm,gl,hu',Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,Accepted,Option.bind_none,Option.map_none,Option.isSome_none,
      Option.orElse_eq_orElse,Option.orElse_eq_or,Option.or_none,guard_true,Option.isSome_some,ite_true,
      Option.toList_none,List.nil_append,List.length_nil]
    refine ⟨issues hscan,rfl,rfl,by simp,?_⟩
    intro n hn
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
    obtain ⟨_,_,he⟩ := List.mem_map.mp hn
    split at he <;> cases he

/-! ## Bulk reductions

Changing the source bits preserves the arity check on each atomic
operation. Re-read each destination element at its own update. -/

private theorem elements {A : Type} {xs : List A} {i : Nat} {ys}
    {f g : A × Nat → Option (Access L Nat .unit)}
    (hy : (xs.zipIdx i).mapM f = some ys)
    (build : ∀ j x b, f (x,j) = some b → ∀ N : Mem L,
      ∃ x' b' N', g (x',j) = some b' ∧ Real.tier b' = 1 ∧
        ∀ src, (effect src b').Ok d N ∧ (effect src b').advance N = N') :
    ∃ (xs' : List A) (ys' : List (Access L Nat .unit)), xs'.length = xs.length ∧ (xs'.zipIdx i).mapM g = some ys' ∧
      (∀ b ∈ ys', Real.tier b = 1) ∧ ∀ src, Scan d M (ys'.map (effect src)) := by
  induction xs generalizing M i ys with
  | nil => exact ⟨[],[],rfl,rfl,by simp,fun _ => trivial⟩
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hy
    obtain ⟨b,hb,ys,hy,_⟩ := hy
    obtain ⟨x',b',N',hb',ht,hok⟩ := build i x b hb M
    obtain ⟨xs',ys',hl,hy',ht',hs⟩ := ih (M := N') hy
    refine ⟨x'::xs',b'::ys',by simp [hl],?_,?_,?_⟩
    · simp [List.zipIdx_cons,List.mapM_cons,hb',hy']
    · simpa [ht] using ht'
    · intro src
      rw [List.map_cons,Scan,(hok src).2]
      exact ⟨(hok src).1,hs src⟩

private theorem arity {op : AtomOp} {x : Nat} {a : AtomUpd}
    (h : AtomUpd.of op [x] = some a) (y : Nat) : ∃ a', AtomUpd.of op [y] = some a' := by
  cases op <;> first | exact ⟨_,rfl⟩ | cases h

set_option maxHeartbeats 700000 in
theorem reduce {dst src k o n v us}
    (h : Instr.step env s (.cpReduce dst src k o n) (v,us) = some (r,z)) :
    ∃ choice, Accepted d M fail s (Instr.step env s (.cpReduce dst src k o n) choice) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨sz,ha,_,⟨hal,hn,hlen⟩,_,hd,ld,hld,_,hs,ls,hls,_,hes,_⟩ := h
  obtain ⟨v',hv⟩ := Mem.read_exists d M ls
  let mk := fun (v : Val) (u,j) => do
    let a ← AtomUpd.of o [(v.part (8 * n) j).getD 0]
    pure (⟨(ld.drop (n * j)).take n,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom a n) none u⟩ : Access L Nat .unit)
  obtain ⟨us',es',hu',he',tier,hscan⟩ := elements (d := d) (M := M) (g := mk v') (f := mk v) hes (by
    rintro j u b hb N
    obtain ⟨u',hr⟩ := Mem.read_exists d N ((ld.drop (n*j)).take n)
    have existsUpdate : ∃ a, mk v' (u',j) = some ⟨(ld.drop (n*j)).take n,
        .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom a n) none u'⟩ := by
      simp only [mk,Option.bind_eq_bind,Option.bind_eq_some_iff] at hb
      obtain ⟨_,h,_⟩ := hb
      obtain ⟨a',h'⟩ := arity h ((v'.part (8 * n) j).getD 0)
      exact ⟨a',by simp [mk,h']⟩
    obtain ⟨a,ha⟩ := existsUpdate
    exact ⟨u',_,N.put ((ld.drop (n*j)).take n) (((Upd.atom a n).eval u').getD u'),
      ha,rfl,fun _ => ⟨okRead hr rfl rfl,rfl⟩⟩)
  have hg := (Option.guard_eq_some' (p := sz % 2 ^ 32 % 16 = 0 ∧ 0 < n ∧
    us'.length = sz % 2 ^ 32 / n) ()).mpr ⟨hal,hn,hu'.trans hlen⟩
  refine ⟨(v',us'),?_⟩
  simp only [mk,Option.bind_eq_bind,Option.pure_def] at he'
  simp only [Instr.step,ha,hg,hd,hld,hs,hls,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  erw [he']
  refine ⟨?_,rfl,rfl,by simp⟩
  let first : Access L Nat .unit := ⟨ls,.read .weak (.feed .src) v'⟩
  change Scan d M (unitSteps ([first] ++ es') ++ [] ++ [])
  rw [List.append_nil,List.append_nil,grouped (by simp [first,Real.tier]) tier (.inl rfl)]
  exact ⟨okRead hv rfl rfl, hscan _⟩

/-! ## Replay of an independent step

Retain choices for the parts of the step independent of memory and use
the actual values for the rest. One-shot queries may fail. A group
completion marker itself makes no read. -/

variable {g : Guard R} {i : Instr R}

private theorem async {dst src k n v}
    (h : Instr.step env s (.cpAsync dst src k n) v = some (r,z)) :
    ∃ v', Accepted d M fail s (Instr.step env s (.cpAsync dst src k n) v') := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨_,hn,_,hbound,_,hd,_,hld,_,hs,hrd⟩ := h
  have hg := (Option.guard_eq_some' ()).mpr hbound
  split at hrd
  · rename_i hz
    refine ⟨v,?_⟩
    simp only [Instr.step,hn,hd,hld,hs,hz,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Accepted,ite_true,List.nil_append]
    refine ⟨?_,rfl,rfl,by simp⟩
    split
    · exact ⟨okWrite rfl rfl,trivial⟩
    · trivial
  · rename_i hnz
    simp only [Option.bind_eq_some_iff] at hrd
    obtain ⟨ls,he,_⟩ := hrd
    obtain ⟨v',hv⟩ := Mem.read_exists d M ls
    refine ⟨v',?_⟩
    simp only [Instr.step,hn,hg,hd,hld,hs,hnz,he,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Accepted,ite_false]
    refine ⟨?_,rfl,rfl,by simp⟩
    split
    · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩
    · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩

set_option maxHeartbeats 1800000 in
/-- `nomap`: the step reads no map in memory. -/
theorem active {choice : Choice i}
    (hi : independent i) (h : Instr.step env s i choice = some (r,z))
    (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)) :
    ∃ q, Accepted d M fail s (Instr.step env s i q) := by
  cases i <;> try cases hi
  case cpBulk =>
    obtain ⟨_ | v,vs⟩ := choice
    · exact bulk h rfl
    refine ⟨(some v,vs),?_⟩
    rw [h]
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
      Option.pure_def] at h
    obtain ⟨_,-,_,-,_,-,_,-,_,-,_,-,lm,-,_,hl,_,-,_,-,_,-,_,-,us,hu,he⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he).symm
    cases us with
    | nil => exact ⟨issues trivial,rfl,rfl,by simp,by simp⟩
    | cons u _ =>
      obtain ⟨l,rfl⟩ := Option.isSome_iff_exists.1 (hl.trans rfl)
      obtain ⟨_,-,hf⟩ := mapM_mem hu u (by simp)
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hf
      obtain ⟨_,-,_,-,_,-,rfl⟩ := hf
      exact (nomap _ List.mem_cons_self _ (List.mem_append_left _ (List.mem_singleton_self _)) _ _ rfl).elim
  case cpAsync => exact async h
  case cpReduce =>
    obtain ⟨v,us⟩ := choice
    exact reduce h
  case tryCancel =>
    obtain ⟨answer,ws⟩ := choice
    exact cancel h
  case ld | ldNc =>
    simp only [Instr.step] at h ⊢
    exact load h (fun _ _ hv => ⟨_,rfl,okRead hv rfl rfl,rfl⟩)
  case atom sem sp k o dst a srcs =>
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,hs,_,hu,_⟩ := h
    obtain ⟨v,hv⟩ := Mem.read_exists d M ls
    obtain ⟨n,hn⟩ := Loaded.exists k v
    have hg := (Option.guard_eq_some' ()).mpr hn
    refine ⟨(v,n),?_⟩
    simp only [Instr.step,ha,he,hs,hu,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case red sem sp k m o a srcs =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,hs,xs,hu,_⟩ := h
    have hl := elems_length he
    obtain ⟨us,hus,hscan⟩ := reduction (d := d) (M := M) k sem (xs := ls.zip xs)
    have hg := (Option.guard_eq_some' (p := us.length = m) ()).mpr (by
      rw [hus,List.length_zip,hl,(mapM_getElem? hu).1,List.length_range,Nat.min_self])
    refine ⟨us,?_⟩
    simp only [Instr.step,ha,he,hs,hu,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨hscan,rfl,rfl,by simp⟩
  case commit =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
      Option.pure_def] at h
    obtain ⟨_,ha,_,hcm,_,hlen,_,hu,_⟩ := h
    obtain ⟨ws,us,hl,hu',hs⟩ := destinations (d := d) (M := M) hlen hu (choose := by
      rintro ⟨w,ad⟩ _ _ bs hb N
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
      obtain ⟨_,hx,ls,he,rfl⟩ := hb
      obtain ⟨v,hv⟩ := Mem.read_exists d N ls
      refine ⟨v,?_⟩
      simp only [hx,he,Option.bind_some,Option.some.injEq,exists_eq_left']
      exact ⟨okRead hv rfl rfl,trivial⟩)
    have hg := (Option.guard_eq_some' ()).mpr hl
    refine ⟨ws,?_⟩
    simp only [Instr.step,ha,hcm,hg,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨issues hs,rfl,rfl,by simp⟩
  case mbInval =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_⟩ := h
    obtain ⟨v,hv⟩ := Mem.read_exists d M ls
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case arrive =>
    obtain ⟨_,n⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,hk,_,hc,_,ht,_⟩ := h
    obtain ⟨v,hv⟩ := Mem.read_exists d M ls
    refine ⟨(v,n),?_⟩
    simp only [Instr.step,ha,he,hk,hc,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case mbTx =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,ht,_⟩ := h
    obtain ⟨v,hv⟩ := Mem.read_exists d M ls
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,he,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case test =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,hh,_,hp,_⟩ := h
    obtain ⟨v,hv⟩ := Mem.read_exists d M ls
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,he,hh,hp,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case cpArrive inc mb =>
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_⟩ := h
    obtain ⟨w,hs⟩ := Mem.read_exists d M ls
    obtain ⟨v,hv⟩ := Mem.read_exists d (M.put ls (((Upd.mb 0 (-1)).eval w).getD w)) ls
    refine ⟨(v,w),?_⟩
    cases inc <;>
      simp only [Instr.step,ha,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted,
        Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨⟨okRead hs rfl rfl,trivial⟩,rfl,rfl,by simp⟩
    · exact ⟨⟨okRead hs rfl rfl,okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case redAsync sem k o a b mb =>
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,hb,x,hx,lm,hlm,_⟩ := h
    obtain ⟨u,hu⟩ := Mem.read_exists d M ls
    cases lm with
    | none =>
      refine ⟨(u,u),?_⟩
      simp only [Instr.step,ha,he,hb,hx,hlm,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
      exact ⟨⟨okRead hu rfl rfl,trivial⟩,rfl,rfl,by simp⟩
    | some lm =>
      obtain ⟨v,hv⟩ := Mem.read_exists d (M.put ls (((Upd.atom x k).eval u).getD u)) lm
      refine ⟨(u,v),?_⟩
      simp only [Instr.step,ha,he,hb,hx,hlm,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
      exact ⟨⟨okRead hu rfl rfl,okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case stAsync k a xs mb =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,ha,_,hq,_,hg,ls,hls,ys,hys,lm,hlm,_⟩ := h
    obtain ⟨v,hv⟩ := signalled (d := d) (M := M) (ls.zip ys) k lm (.mb 0 (-((k * xs.length : Nat) : Int))) rfl
    have hg := (Option.guard_eq_some' ()).mpr hg
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,hq,hg,hls,hys,hlm,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨issues (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using hv),rfl,rfl,by simp⟩
  case mma => exact product h
  case tcCp => exact tcCp h
  case tmapReplace w a f v =>
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,ha,l,hl,n,hv,_,-,_⟩ := h
    obtain ⟨x,hx⟩ := Mem.read_exists d M l
    suffices hy : ∃ y, Instr.step env s (.tmapReplace w a f v) (x,y) =
        some (⟨[[.acc ⟨l,.rmw .weak (.atom (.exch y) 128) none x⟩]],[]⟩,s.adv) by
      obtain ⟨y,hy⟩ := hy
      exact ⟨(x,y),by rw [hy]; exact ⟨⟨okRead hx rfl rfl,trivial⟩,rfl,rfl,by simp⟩⟩
    simp only [Instr.step,ha,hl,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,
      Option.guard_eq_some',exists_and_right,exists_const,and_true]
    have hlen : l.length = 128 := by
      simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
      obtain ⟨_,-,hl⟩ := hl
      simpa using (mapM_getElem? hl).1
    rw [hlen]
    cases x
    case num k =>
      cases hk : env.mapOf k with
      | none => exact ⟨0,by simp [hk]⟩
      | some m =>
        by_cases he : env.Reads (m.set f n)
        · obtain ⟨y,hy,he⟩ := he
          exact ⟨y,by simpa [hk] using (⟨hy,.inl he⟩ : y < 2 ^ 1024 ∧
            (env.mapOf y = some (m.set f n) ∨ ¬env.Reads (m.set f n)))⟩
        · exact ⟨0,by simpa [hk] using (⟨by norm_num,.inr he⟩ : 0 < 2 ^ 1024 ∧
            (env.mapOf 0 = some (m.set f n) ∨ ¬env.Reads (m.set f n)))⟩
    all_goals exact ⟨0,by simp⟩
  all_goals
    refine ⟨choice,?_⟩
    rw [h]
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
  case trap => cases h
  case clcQuery =>
    obtain ⟨_,_,h⟩ := h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> exact ⟨trivial,rfl,rfl,by simp⟩
  case st =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := h
    exact ⟨stores _ _ _,rfl,rfl,by simp⟩
  case mbInit =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩ := h
    exact ⟨⟨okWrite rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case unpack w ds a =>
    obtain ⟨v,_,rfl,rfl⟩ := h
    have hc := registerClocks Prod.fst (fun p => v / 2 ^ (p.2 * w) % 2 ^ w) ds.zipIdx s
    exact ⟨trivial,hc.1,hc.2,by simp⟩
  all_goals
    cases_type* And Exists
    subst_vars
    exact ⟨trivial,rfl,rfl,by simp⟩

/-- Keep the step equation so a caller can track the chosen register
state even when an instruction issues no events. -/
theorem accepted (line : env.code[s.pc]? = some (g,i))
    (hf : s.fault = false) (hg : g.eval env s = some true) {q : Choice i}
    (hq : Accepted d M fail s (Instr.step env s i q)) :
    ∃ r' z', Instr.step env s i q = some (r',z') ∧
      Valid env s r' z' ∧ Serial d M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r'.own.flatten) ∧
      ∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = fail := by
  cases he : Instr.step env s i q with
  | none => rw [he] at hq; cases hq
  | some p =>
    obtain ⟨r',z'⟩ := p
    rw [he] at hq
    refine ⟨r',z',rfl,?_,hq⟩
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,hg,he]⟩

/-- A valid independent step can be taken again on the current serial
memory. It advances neither clock and answers cancellations with failure. -/
theorem replay (d : L → Space) (M : Mem L) (fail : Nat)
    (line : env.code[s.pc]? = some (g,i))
    (off : g.eval env s = some false ∨ independent i)
    (h : Valid env s r z)
    (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)) :
    ∃ r' z', Valid env s r' z' ∧ Serial d M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r'.own.flatten) ∧
      ∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = fail := by
  unfold Valid at h
  rw [line] at h
  obtain ⟨q,h⟩ := h
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨_,hf,b,hg,h⟩ := h
  cases b with
  | false =>
    refine ⟨⟨[],[]⟩,s.adv,?_,trivial,rfl,rfl,by simp⟩
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,hg]⟩
  | true =>
    have hi := off.resolve_left (by simp [hg])
    obtain ⟨q',hq⟩ := active (d := d) (M := M) (fail := fail) hi (choice := q) h nomap
    obtain ⟨r',z',_,taken⟩ := accepted line hf hg hq
    exact ⟨r',z',taken⟩

end Lachesis.Exist.Single
