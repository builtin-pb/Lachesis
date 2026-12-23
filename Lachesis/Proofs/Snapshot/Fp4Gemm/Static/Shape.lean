import Proofs.Kit.Flow.Silent
import Proofs.Kit.Copy
import Proofs.Kit.Lines
import Proofs.Kit.Warp.Transfer

/-! # What record a call leaves

One lemma for each kind of call, for calls whose operands are numbers. From `Took e s i r z` it gives

* the record `r`, written out: the stages of the thread's own events, and the units it starts, one list each. A footprint is
  the caller's, by a hypothesis that says what the address reaches (`e.mbar w a = some fp`, `e.elems … = some ls`). What the
  step chose stays unknown: the values read, and at a meeting `mt : Meet`, the warp's offers and two values of its word;
* the state `z`, as a change of `s`.

A call that meets its warp may fail there; its lemma supposes `z.fault = false`. (A failed one leaves its offer alone:
`Warp.instr_fault`.) Its record begins with the two stages `syncEvs e s x false mt` of the meeting, `x` being what it offers,
which `syncs` writes out. Work that lands in several CTAs starts one unit for each: the caller lists the landings.

| call | lemma |
| --- | --- |
| `waitLoop … .parity … []` | `wait` |
| `arrive`, `mbInit`, `commit` | `arrive`, `fresh`, `commit` |
| `ld`, `st` | `load` (its registers: `loaded`), `store` |
| `cpBulk` of a tile, inward to one CTA with an mbarrier; outward | `copied`, `copyOut` |
| `tcCp`, `mma` | `scale`, `multiply` (its operands: `operands`) |
| `tcLd`, `tcWait` | `fetch` (its registers: `loaded`), `reported` |
| `alloc` in a pair: a lane that does not lead its warp, the even CTA's leader, the odd one's | `allocMate`, `allocEven`, `allocOdd` |
| `dealloc`, `relinquish` in a pair | `dealloc`, `relinquish` |
| `bar … .sync`, `cluArrive`, `cluWait` | `barrier`, `cluArrive`, `cluWait` |
| `shfl` of the first lane's value, `elect` | `share`, `elect` |
| `fence`, `groupCommit`, `asyncWait`, `exit` | `fence`, `groupCommit`, `asyncWait`, `exit` |
| `mapa`, `policy`, `createPolicy`, `prefetchMap` | `mapa`, `policy`, `createPolicy`, `prefetchMap` | -/
namespace Lachesis.Static.Shape
open Flow

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {fp : List L} {a d k n : Nat}

/-- Take a call's step apart into the equations of its values. -/
local macro "invert " h:ident : tactic => `(tactic|
  simp only [Instr.step,loadStep,TState.val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
    Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at $h:ident)

/-! ## mbarriers -/

/-- The poll, then the wait that returned. -/
theorem wait {o : Rd} {sc : Scope} {q t : Nat} (at_ : e.mbar (.sp .shared) a = some fp)
    (run : Took e s (.waitLoop o sc d (.imm a) .parity (.imm q) [] d false (some (.imm t))) r z) :
    ∃ v w, r = ⟨[[.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity (q % 2 == 1))) v⟩],
      [.acc ⟨fp,.read (.strong o sc) (.wait (.parity (q % 2 == 1))) w⟩]],[]⟩ ∧ z = (s.set d 1).adv := by
  obtain ⟨⟨v,w⟩,step⟩ := run
  invert step
  obtain ⟨_,found,_,_,_,one,_,_,rfl,rfl⟩ := step
  cases at_.symm.trans found; cases one
  exact ⟨v,w,rfl,rfl⟩

theorem count {c : MbCount} (h : mbCount n = some c) : c.1 = n := by
  unfold mbCount at h; split at h <;> cases h; rfl

theorem arrive {o : Strength (Rd × Wr)} {sp : Win} {tx : Nat} (at_ : e.mbar sp a = some fp)
    (run : Took e s (.arrive o sp d (.imm a) (.imm k) (.imm tx)) r z) :
    ∃ v n, r = ⟨[[.acc ⟨fp,.rmw o (.mb (k % 2^32) ((tx % 2^32 : Nat) : Int)) (some .ret) v⟩]],[]⟩ ∧
      z = (s.set d (Phase.state v n)).adv := by
  obtain ⟨⟨v,n⟩,step⟩ := run
  invert step
  obtain ⟨_,found,_,size,rfl,rfl⟩ := step
  cases at_.symm.trans found; rw [count size]
  exact ⟨v,n,rfl,rfl⟩

theorem fresh (at_ : e.mbar (.sp .shared) a = some fp) (run : Took e s (.mbInit (.imm a) (.imm n)) r z) :
    ∃ c : MbCount, c.1 = n % 2^32 ∧ r = ⟨[[.acc ⟨fp,.fresh c⟩]],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run
  invert step
  obtain ⟨_,found,c,size,rfl,rfl⟩ := step
  cases at_.symm.trans found
  exact ⟨c,count size,rfl,rfl⟩

/-! ## Work that lands in several places -/

/-- The units of a list of landings, each made of what its landing reaches and of the values chosen for it. -/
theorem landed {α β γ φ : Type} {land : α → Option φ} {body : φ → β → γ} {f : α × β → Option γ}
    (each : ∀ p u, f p = some u → ∃ x, land p.1 = some x ∧ u = body x p.2) :
    ∀ {ds : List α} {vs : List β} {fps : List φ} {us : List γ}, vs.length = ds.length → (ds.zip vs).mapM f = some us →
      ds.mapM land = some fps → us = (fps.zip vs).map (fun p => body p.1 p.2) ∧ us.length = ds.length ∧ fps.length = ds.length
  | [], vs, fps, us, _, hu, hf => by simp at hu hf; subst hu hf; simp
  | d :: ds, [], _, _, len, _, _ => by simp at len
  | d :: ds, v :: vs, fps, us, len, hu, hf => by
    simp only [List.zip_cons_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu hf
    obtain ⟨u,hu,us,hus,rfl⟩ := hu
    obtain ⟨x,hx,xs,hxs,rfl⟩ := hf
    obtain ⟨y,hy,rfl⟩ := each _ _ hu
    cases hx.symm.trans hy
    obtain ⟨rfl,l,m⟩ := landed each (by simpa using len) hus hxs
    simp only [List.length_map] at l
    exact ⟨rfl,by simpa using l,by simpa using m⟩

theorem const {α β γ : Type} {xs : List α} {ys : List β} (h : xs.length = ys.length) (c : γ) :
    xs.map (fun _ => c) = ys.map fun _ => c := by simp [List.map_const',h]

/-- `as`: the address in each CTA of the mask; `fps`: the mbarrier there. -/
theorem commit {mask : Option Nat} {as : List (Win × Option Nat)} {fps : List (List L)}
    (there : (e.dests .cluster mask).map (fun d => (d.1,d.2 a)) = as)
    (at_ : as.mapM (fun x => x.2.bind (e.mbar x.1)) = some fps) (run : Took e s (.commit (.imm a) (mask.map .imm)) r z) :
    ∃ ws : List Val, ws.length = fps.length ∧ r = ⟨[fps.map fun _ => .issue .commit],
      (fps.zip ws).map fun p => [.signal p.1 (.mb 1 0) p.2]⟩ ∧ z = s.adv := by
  obtain ⟨ws,step⟩ := run
  have mask' : (mask.map Src.imm).mapM (s.val e) = some mask := by cases mask <;> rfl
  simp only [Instr.step,mask'] at step
  invert step
  obtain ⟨_,size,us,hu,rfl,rfl⟩ := step
  subst there
  rw [List.mapM_map] at at_
  obtain ⟨eq,l,m⟩ := landed (body := fun fp w => [Access.signal fp (.mb 1 0) w]) (fun p u h => by
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨b,hb,x,hx,rfl⟩ := h
    exact ⟨x,by simp [hb,hx],rfl⟩) size hu at_
  exact ⟨ws,size.trans m.symm,by rw [const (l.trans m.symm),eq],rfl⟩

/-! ## Loads and stores -/

/-- The state after the numbers `ns` have gone to the registers `ds`. -/
def fill (s : State) (ds ns : List Nat) : State := (ds.zip ns).foldl (fun t p => t.set p.1 p.2) s

/-- Nothing else changes. -/
theorem fill_rest (ds ns : List Nat) (s : State) : fill s ds ns = { s with regs := (fill s ds ns).regs } := by
  unfold fill
  generalize ds.zip ns = l
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons]; conv_lhs => rw [ih]
                   rfl

theorem fill_out {ds ns : List Nat} (no : d ∉ ds) : (fill s ds ns).regs d = s.regs d :=
  Warp.fold_regs_out (g := Prod.fst) (fun t a y ne => by simp [TState.set,ne]) _ _
    fun m => no (by obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp m; exact (List.of_mem_zip h).1)

/-- Each register has its number, where they are distinct. -/
theorem loaded {ds ns : List Nat} (once : ds.Nodup) {j : Nat} (hd : ds[j]? = some d) (hn : ns[j]? = some n) :
    (fill s ds ns).regs d = some n := by
  induction ds generalizing ns s j with
  | nil => simp at hd
  | cons a ds ih =>
    cases ns with
    | nil => simp at hn
    | cons m ns =>
      obtain ⟨no,once⟩ := List.nodup_cons.mp once
      cases j with
      | zero =>
        cases Option.some.inj hd; cases Option.some.inj hn
        exact (fill_out (s := s.set d n) no).trans (by simp [TState.set])
      | succ j => exact ih (s := s.set a m) once hd hn

theorem fill_loads (ds : List Nat) (cs : List (Val × Nat)) :
    (ds.zip cs).foldl (fun (t : State) (d, _, n) => t.set d n) s = fill s ds (cs.map (·.2)) := by
  rw [fill,List.zip_map_right,List.foldl_map]; rfl

theorem load {o : Strength Rd} {sp : Win} {ds : List Nat} {ls : List (List L)} (at_ : e.elems sp k ds.length a = some ls)
    (run : Took e s (.ld o sp k ds (.imm a)) r z) :
    ∃ cs : List (Val × Nat), cs.length = ls.length ∧ (∀ c ∈ cs, Loaded k c.1 c.2) ∧
      r = ⟨[(ls.zip cs).map fun p => .acc ⟨p.1,.read o .ret p.2.1⟩],[]⟩ ∧ z = (fill s ds (cs.map (·.2))).adv := by
  obtain ⟨cs,step⟩ := run
  invert step
  obtain ⟨_,found,_,⟨size,fits⟩,rfl,rfl⟩ := step
  cases at_.symm.trans found
  refine ⟨cs,size.trans (Lachesis.elems_length at_).symm,fits,rfl,congrArg TState.adv (fill_loads _ _)⟩

theorem vals {α : Type} (f : α → Nat) (xs : List α) : (xs.map fun x => Src.imm (f x)).mapM (s.val e) = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,TState.val]

theorem store {o : Strength Wr} {sp : Win} {α : Type} {xs : List α} {f : α → Nat} {ls : List (List L)}
    (at_ : e.elems sp k xs.length a = some ls) (run : Took e s (.st o sp k (.imm a) (xs.map fun x => .imm (f x))) r z) :
    r = ⟨[(ls.zip (xs.map f)).map fun p => .acc ⟨p.1,.write o (p.2 % 2^(8*k))⟩],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,vals,List.length_map] at step
  invert step
  obtain ⟨_,found,rfl,rfl⟩ := step
  cases at_.symm.trans found
  exact ⟨rfl,rfl⟩

/-! ## Copies and multiplies -/

theorem coords (g : Nat → Int) (cs : List Nat) :
    (cs.map Src.imm).mapM (fun c => (s.val e c).map g) = some (cs.map g) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,List.mapM_cons,ih]; rfl

/-- A box of a tensor, read from the global bytes `ls`, for one CTA: `d` moves an address there. `ps` is the box: each shared
address with its global one, or with none where the tensor ends, which gets a zero. The mbarrier `lm` there is told of all. -/
theorem copied {dw : Win} {dst src m : Nat} {cs : List Nat} {mask : Option Nat} {g : Bool} {map : Tmap} {d : Win × (Nat → Option Nat)}
    (there : e.dests dw mask = [d]) (placed : e.tmap src = some map)
    (run : Took e s (.cpBulk dw (.sp .global) (.imm dst) (.imm src) (.tile [cs.map .imm]) (some (.imm m)) (mask.map .imm) g) r z) :
    ∃ ps ls ld lm lf v w, map.bytes (cs.map (toInt 32)) dst = some ps ∧ (ps.filterMap (·.1)).mapM (e.locate (.sp .global) 1) = some ls ∧
      (ps.filter (·.1.isSome)).mapM (fun p => (d.2 p.2).bind (e.locate d.1 1)) = some ld ∧
      (ps.filter (·.1.isNone)).mapM (fun p => (d.2 p.2).bind (e.locate d.1 1)) = some lf ∧
      ((d.2 m).bind fun b => if g then (e.rank b).bind fun x => (e.rank m).bind fun y => e.mapa b (route g x y) else some b).bind (e.mbar d.1) = some lm ∧
      r = tileRec ls ld lm lf ps.length v w ∧ z = s.adv := by
  obtain ⟨⟨vm,vs⟩,step⟩ := run
  have mask' : (mask.map Src.imm).mapM (s.val e) = some mask := by cases mask <;> rfl
  have cs' : (cs.map Src.imm).mapM (s.val e) = some cs := by simpa using vals (e := e) (s := s) id cs
  have mb : (some (Src.imm m)).mapM (s.val e) = some (some m) := rfl
  have num (n : Nat) : s.val e (.imm n) = some n := rfl
  rcases vm with _ | _ <;> rcases vs with _ | ⟨⟨v,w⟩,_ | ⟨_,_⟩⟩ <;>
    simp [Instr.step,Env.copies_tile,mask',cs',mb,coords,there,placed,Option.bind_eq_some_iff,Option.or_none,List.partition_eq_filter_filter,
      filterMap_filter_isSome,not_comp_isSome,num,-List.mapM_map] at step
  obtain ⟨_,_,⟨⟨origin,tiled⟩,space,box⟩,_,hs,_,_,b,sg,⟨hd,hz,hb,hg⟩,rfl,rfl⟩ := step
  rename_i ps ls ld lf
  obtain ⟨lm,signal,rfl⟩ : ∃ lm, ((d.2 m).bind fun b => if g then (e.rank b).bind fun x => (e.rank m).bind fun y => e.mapa b (route g x y) else some b).bind
      (e.mbar d.1) = some lm ∧ sg = .signal lm (.mb 0 (-ps.length)) w := by
    rw [hb,Option.bind_some]
    cases g <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.bind_eq_some_iff,Option.some.injEq] at hg ⊢
    · obtain ⟨lm,h1,h2⟩ := hg; exact ⟨lm,⟨_,rfl,h1⟩,h2.symm⟩
    · obtain ⟨x,hx,y,hy,c,hc,lm,h1,h2⟩ := hg; exact ⟨lm,⟨c,⟨x,hx,y,hy,hc⟩,h1⟩,h2.symm⟩
  exact ⟨ps,ls,ld,lm,lf,v,w,box,hs,hd,hz,signal,by simp [tileRec,origin,tiled,space,box,guard],rfl⟩

/-- What copy `q` of a `tcgen05.cp` reads in the CTA `c` and the cells it fills there, at Tensor Memory address `a`. -/
def drawn (e : Env Nat L) (sh : CpShape) (a : Nat) (dc : Desc) (p : Side L × Nat) : Option (List L × List L) := do
  let ls ← (sh.words.mapM fun (r, j) => do
    let (w, a) ← p.1.sh (e.window + dc.address false 4 r j); e.bytes w 4 4 a).map List.flatten
  let cs ← (← (sh.words.map fun (r, j) => tmemAt a (sh.lane p.2 r) j).mapM (e.locate (.sp .tmem) 1)).mapM p.1.tm
  pure (ls,cs)

/-- What the unit of the `h`-th CTA of a multiply reads, and the cells it writes. -/
def taken (e : Env Nat L) (x : Mma) (ss : List (Side L)) (h : Nat) : Option (List (List L × AsyncOperand) × List L) := do
  pure (← e.mmaReads x ss h,← e.mmaCells x (← ss[h]?).tm ss.length h)

/-! ## Calls without a meeting -/

theorem fence {f : Fence} (run : Took e s (.fence f) r z) : r = ⟨[[.fence f]],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run; cases step; exact ⟨rfl,rfl⟩

theorem groupCommit {b : Bool} (run : Took e s (.groupCommit b) r z) : r = ⟨[[.commitGroup b]],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run; cases step; exact ⟨rfl,rfl⟩

theorem asyncWait {w : AsyncWait} (run : Took e s (.asyncWait w) r z) : r = ⟨[[.asyncWait w]],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run; cases step; exact ⟨rfl,rfl⟩

theorem exit (run : Took e s .exit r z) : r = ⟨[[.exit]],[]⟩ ∧ z = { s with pc := e.code.length } := by
  obtain ⟨_,step⟩ := run; cases step; exact ⟨rfl,rfl⟩

theorem mapa {b x : Nat} (at_ : e.mapa a b = some x) (run : Took e s (.mapa d (.imm a) (.imm b)) r z) :
    r = ⟨[],[]⟩ ∧ z = (s.set d x).adv := by
  obtain ⟨_,step⟩ := run
  invert step
  obtain ⟨_,found,rfl,rfl⟩ := step
  cases at_.symm.trans found
  exact ⟨rfl,rfl⟩

theorem policy (run : Took e s (.policy (.imm a)) r z) : r = ⟨[],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run
  invert step
  obtain ⟨_,_,rfl,rfl⟩ := step
  exact ⟨rfl,rfl⟩

theorem createPolicy (run : Took e s (.createPolicy d (.imm a)) r z) :
    ∃ n < 2^64, r = ⟨[],[]⟩ ∧ z = { s.set d n with policies := s.policies.insert n }.adv := by
  obtain ⟨n,step⟩ := run
  invert step
  obtain ⟨_,_,rfl,rfl⟩ := step
  exact ⟨n % 2^64,Nat.mod_lt _ (by decide),rfl,rfl⟩

theorem prefetchMap (run : Took e s (.prefetchMap (.imm a)) r z) : r = ⟨[],[]⟩ ∧ z = s.adv := by
  obtain ⟨_,step⟩ := run
  invert step
  obtain ⟨_,_,rfl,rfl⟩ := step
  exact ⟨rfl,rfl⟩

/-! ## Meetings -/

/-- The two stages of a meeting that orders no memory: the lane's offer and arrival, then its wait for the warp. -/
theorem syncs {x : Nat} {mt : Meet} : syncEvs e s x false mt =
    [[.meet (e.meet s.meets) ⟨s.pc,x⟩ mt.1,.acc ⟨[e.meet s.meets],.rmw .weak .rendezvousArrive none mt.2.1⟩],
      [.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached e.peers)) mt.2.2⟩]] := rfl

/-- A meeting that did not fail. -/
theorem met {i : Instr Nat} {x : Nat} {mt : Meet} {rest : List (List (Ev L))} {s' : Option State} {ok : Bool}
    (step : meetStep e s i x false mt rest s' ok = some (r,z)) (good : z.fault = false) :
    ∃ y, s' = some y ∧ MeetOk s mt.1 ∧ ok ∧ r = ⟨syncEvs e s x false mt ++ rest,[]⟩ ∧ z = { y with meets := y.meets + 1 }.adv := by
  simp only [meetStep] at step
  invert step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step
  · rename_i both
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
    cases s' with
    | none => cases good
    | some y => exact ⟨y,rfl,(Bool.and_eq_true_iff.mp both).1,(Bool.and_eq_true_iff.mp both).2,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
    cases good

section
variable (good : z.fault = false)
include good

theorem barrier {b c : Nat} {id : BarId} (name : id.val = b % 2^32) (size : e.barCount (n % 2^32) true = some c)
    (run : Took e s (.bar (.imm b) (.imm n) .sync) r z) :
    ∃ mt u v, r = ⟨syncEvs e s id.val false mt ++
        [[.acc ⟨[e.bar id],.rmw (.strong (.relaxed,.release) .cta) (.bar (n % 2^32,none) 0 c (weight e)) none u⟩],
          [.acc ⟨[e.bar id],.read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]],[]⟩ ∧
      z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,u,v⟩,step⟩ := run
  simp only [Instr.step,TState.barId] at step
  invert step
  obtain ⟨id',which,_,size',step⟩ := step
  have : id' = id := by split at which <;> cases which; exact Fin.ext name.symm
  subst this
  cases size.symm.trans size'
  obtain ⟨_,same,_,_,rfl,rfl⟩ := met step good; cases same
  exact ⟨mt,u,v,rfl,rfl⟩

theorem cluArrive {o : Wr} (run : Took e s (.cluArrive o) r z) :
    s.clu % 2 = 0 ∧ ∃ mt u, r = ⟨syncEvs e s 0 false mt ++
        [[.acc ⟨[e.round (s.clu/2)],.rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none u⟩]],[]⟩ ∧
      z = { s with clu := s.clu + 1, meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,u⟩,step⟩ := run
  invert step
  obtain ⟨_,even,step⟩ := step
  obtain ⟨_,same,_,_,rfl,rfl⟩ := met step good; cases same
  exact ⟨even,mt,u,rfl,rfl⟩

theorem cluWait (run : Took e s .cluWait r z) :
    s.clu % 2 = 1 ∧ ∃ mt w, r = ⟨syncEvs e s 0 false mt ++
        [[.acc ⟨[e.round (s.clu/2)],.read (.strong .acquire .cluster) (.wait (.reached e.cluSize)) w⟩]],[]⟩ ∧
      z = { s with clu := s.clu + 1, meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,w⟩,step⟩ := run
  invert step
  obtain ⟨_,odd,step⟩ := step
  obtain ⟨_,same,_,_,rfl,rfl⟩ := met step good; cases same
  exact ⟨odd,mt,w,rfl,rfl⟩

/-- The wait for the lane's own `tcgen05.ld`s. -/
theorem reported (run : Took e s (.tcWait false) r z) :
    ∃ mt, r = ⟨syncEvs e s 0 false mt ++ [[.asyncWait (.tc false)]],[]⟩ ∧ z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨mt,step⟩ := run
  obtain ⟨_,same,_,_,rfl,rfl⟩ := met step good; cases same
  exact ⟨mt,rfl,rfl⟩

/-- A shuffle that sends the first lane's value. -/
theorem share {p : Nat} (run : Took e s (.shfl .idx d p (.imm a) (.imm 0) (.imm 31) (.imm 4294967295)) r z) :
    ∃ mt o, mt.1 0 = some o ∧ r = ⟨syncEvs e s (a % 2^32) false mt,[]⟩ ∧
      z = { (s.set d o.arg).set p 1 with meets := s.meets + 1 }.adv := by
  obtain ⟨mt,step⟩ := run
  have source : shflSrc .idx e.lane 0 31 = (0,true) := Warp.shflSrc_idx_last (b := 0) rfl rfl
  simp only [Instr.step,TState.val,source,Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨_,sent,_,_,rfl,rfl⟩ := met step good
  obtain ⟨o,got,rfl⟩ := Option.map_eq_some_iff.mp sent
  exact ⟨mt,o,got,by rw [List.append_nil],rfl⟩

/-- `x` is what the lane offers and `l` the lane the warp picks. -/
theorem elect {p : Nat} (run : Took e s (.elect d p (.imm 4294967295)) r z) :
    ∃ mt x l, e.lanes.testBit x ∧ (s.elected = none ∨ s.elected = some x) ∧
      l = ((List.finRange 32).findSome? fun j => (mt.1 j).map (·.arg)).getD x ∧ r = ⟨syncEvs e s x false mt,[]⟩ ∧
      z = { (s.set d l).set p (if l = e.lane.val then 1 else 0) with elected := some l, meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,x⟩,step⟩ := run
  invert step
  obtain ⟨_,on,_,once,step⟩ := step
  obtain ⟨_,same,_,_,rfl,rfl⟩ := met step good; cases same
  exact ⟨mt,x,_,on,once,rfl,by rw [List.append_nil],rfl⟩

/-- `ls`: the cells of the registers `ds`. -/
theorem fetch {sh : TcShape} {pk : Bool} {ds : List Nat} {o h : Nat} {ls : List L}
    (at_ : e.tcCells sh pk ds.length (tmemAt a 0 o) h = some ls) (run : Took e s (.tcLd sh pk ds (.imm a) o h) r z) :
    ∃ mt, ∃ cs : List (Val × Nat), cs.length = ls.length ∧ (∀ c ∈ cs, Loaded 4 c.1 c.2) ∧
      r = ⟨[.issue .tcLd] :: syncEvs e s (tmemAt a 0 o) false mt,[(ls.zip cs).map fun p => ⟨[p.1],.read .weak (.feed .tmem) p.2.1⟩]⟩ ∧
      z = { fill s ds (tcPack pk (cs.map fun c : Val × Nat => c.2)) with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,cs⟩,step⟩ := run
  obtain ⟨_,same,_,found,size,fits,step⟩ := tcLdStep_cases step
  cases same; cases at_.symm.trans found
  rcases tcIssue_cases step with ⟨_,rfl,eq⟩ | ⟨_,_,rfl⟩
  · refine ⟨mt,cs,size,fits,rfl,eq.trans ?_⟩
    change ({ fill s ds _ with meets := (fill s ds _).meets + 1 } : State).adv = _
    rw [fill_rest]
  cases good

/-! ## The allocator

`la` and `lb` are the words of the CTA's own allocator and of its pair's other one, `k` the units asked for. -/

theorem allocMate (idle : e.leads = false) (run : Took e s (.alloc (.imm a) (.imm n)) r z) :
    ∃ mt w, r = ⟨syncEvs e s (Nat.pair n a) false mt ++ [[.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached (e.peers+1))) w⟩]],[]⟩ ∧
      z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,v,b,u,w,w',pv,blk⟩,step⟩ := run
  invert step
  obtain ⟨_,_,_,_,_,_,_,_,step⟩ := step
  obtain ⟨_,none',⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases step
  · rw [idle] at none'; cases none'
    exact ⟨mt,w',rfl,rfl⟩
  cases good

variable {la lb : L} {p : Pair L} {ld : List L} {rk : Nat} (first : e.leads = true) (units : nUnits n = some k)
  (word : e.alloc = some la) (peer : e.pair = some p) (other : p.peer la = some lb)

section
variable (home : e.rank e.window = some rk) (at_ : e.bytes (.sp .shared) 4 4 a = some ld)
include first units word peer home at_

/-- The even CTA's leader takes base `b` in both CTAs, hands it over and stores its address. -/
theorem allocEven (other : p.peer la = some lb) (even : rk % 2 = 0) (run : Took e s (.alloc (.imm a) (.imm n)) r z) :
    ∃ mt b mine theirs v pv u w w', ∃ blk : Bool, v.fits b k ∧ pv.fits b k ∧ e.span (unitCols*b) tmemLanes (unitCols*k) = some mine ∧
      mine.mapM p.peer = some theirs ∧
      r = ⟨syncEvs e s (Nat.pair n a) false mt ++ ([[.acc ⟨[la],.rmw .weak (.alloc b k) (some (.wait (.room k))) v⟩],
          [.acc ⟨[lb],.rmw .weak (.alloc b k) (some (.wait (.room k))) pv⟩],
          [.acc ⟨mine ++ theirs,.rmw .weak (.alloc b k) none u⟩],
          [.acc ⟨[p.hand],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (.num 0)⟩],
          [.acc ⟨[p.hand],.write (.strong .relaxed .cluster) (b+1)⟩],
          [.acc ⟨ld,.write .weak (unitCols*b)⟩]] ++
          (if blk then [[.acc ⟨[p.hand],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (.num 0)⟩]] else []) ++
          [[.acc ⟨[e.meet s.meets],.rmw .weak .rendezvousArrive none w⟩],
          [.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached (e.peers+1))) w'⟩]]),[]⟩ ∧
      z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,v,b,u,w,w',pv,blk⟩,step⟩ := run
  simp only [Instr.step,TState.val,units,word,at_,Env.sides,peer,home,Option.bind_eq_bind,Option.bind_some,Option.any_some,
    Option.isSome_some,Bool.true_and,Option.toList_some,List.map_cons,List.map_nil,Option.pure_def,even] at step
  obtain ⟨mid,hmid,⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases step
  swap; · cases good
  simp only [first,ite_true,show (0 == 1) = false from rfl,show (0 == 0) = true from rfl,show (1 == 0) = false from rfl,
    Bool.false_eq_true,ite_false,Option.guard_eq_some',Option.bind_eq_some_iff,Option.some.injEq,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,List.mapM_cons,List.mapM_nil,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,other,Front.mapM_some_self] at hmid
  obtain ⟨_,⟨fit,fit'⟩,_,⟨_,⟨mine,hm,rfl⟩,_,⟨theirs,⟨mine',hm',ht⟩,rfl⟩,rfl⟩,rfl⟩ := hmid
  cases hm.symm.trans hm'
  refine ⟨mt,b,mine,theirs,v,pv,u,w,w',blk,fit,fit',hm,ht,?_,rfl⟩
  cases blk <;> simp

/-- The odd CTA's leader waits for the base, stores its address and empties the pair's byte. -/
theorem allocOdd (odd : rk % 2 = 1) (run : Took e s (.alloc (.imm a) (.imm n)) r z) :
    ∃ mt b w w', r = ⟨syncEvs e s (Nat.pair n a) false mt ++
        [[.acc ⟨[p.hand],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩],
          [.acc ⟨ld,.write .weak (unitCols*b)⟩],
          [.acc ⟨[p.hand],.write (.strong .relaxed .cluster) 0⟩],
          [.acc ⟨[e.meet s.meets],.rmw .weak .rendezvousArrive none w⟩],
          [.acc ⟨[e.meet s.meets],.read .weak (.wait (.reached (e.peers+1))) w'⟩]],[]⟩ ∧
      z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,v,b,u,w,w',pv,blk⟩,step⟩ := run
  simp only [Instr.step,TState.val,units,word,at_,Env.sides,peer,home,Option.bind_eq_bind,Option.bind_some,Option.any_some,
    Option.isSome_some,Bool.true_and,Option.toList_some,List.map_cons,List.map_nil,Option.pure_def,odd] at step
  obtain ⟨mid,hmid,⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases step
  swap; · cases good
  simp only [first,ite_true,show (1 == 1) = true from rfl,Option.some.injEq] at hmid
  subst hmid
  exact ⟨mt,b,w,w',rfl,rfl⟩
end

omit first in
include word peer other in
/-- The leader's free of the units at column `a`; then a lane may wait for the other CTA's. -/
theorem dealloc {cs : List L} (units : nUnits n = some k) (at_ : e.span a tmemLanes (unitCols*k) = some cs)
    (run : Took e s (.dealloc (.imm a) (.imm n)) r z) :
    ∃ mt v u w, ∃ blk : Bool, r = ⟨syncEvs e s (Nat.pair n a) false mt ++
        ((if e.leads then [[.acc ⟨[la],.rmw .weak (.dealloc a k) none v⟩,.acc ⟨cs,.rmw .weak (.dealloc a k) none u⟩]] else []) ++
          if blk then [[.acc ⟨[lb],.read .weak (.wait (.freed a k)) w⟩]] else []),[]⟩ ∧
      z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,v,u,w,blk⟩,step⟩ := run
  simp only [Instr.step,TState.val,units,word,at_,Env.peerWait,peer,other,Option.bind_eq_bind,Option.bind_some,Option.toList_some,
    List.map_cons,List.map_nil,Option.pure_def] at step
  obtain ⟨mid,hmid,⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases step
  swap; · cases good
  refine ⟨mt,v,u,w,blk,?_,rfl⟩
  cases lead : e.leads <;> simp only [lead,ite_true,Bool.false_eq_true,ite_false,Option.some.injEq] at hmid ⊢ <;> rw [← hmid]

include word peer other in
/-- The leader gives up the permit to allocate; then a lane may wait for the other CTA's to do so. -/
theorem relinquish (run : Took e s .relinquish r z) :
    ∃ mt v w, ∃ blk : Bool, r = ⟨syncEvs e s 0 false mt ++ ((if e.leads then [[.acc ⟨[la],.rmw .weak .relinquish none v⟩]] else []) ++
          if blk then [[.acc ⟨[lb],.read .weak (.wait .relinquished) w⟩]] else []),[]⟩ ∧
      z = { s with meets := s.meets + 1 }.adv := by
  obtain ⟨⟨mt,v,w,blk⟩,step⟩ := run
  simp only [Instr.step,word,Env.peerWait,peer,other,Option.bind_eq_bind,Option.bind_some,Option.toList_some,
    List.map_cons,List.map_nil] at step
  obtain ⟨mid,hmid,⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases step
  swap; · cases good
  refine ⟨mt,v,w,blk,?_,rfl⟩
  cases lead : e.leads <;> simp only [lead,ite_true,Bool.false_eq_true,ite_false,Option.some.injEq] at hmid ⊢ <;> rw [← hmid]
end

end Lachesis.Static.Shape
