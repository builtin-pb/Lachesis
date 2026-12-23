import Proofs.Snapshot.Fp8Gemm.Defined.Scaled
import Proofs.Kit.Barriers.Continue.Packed

/-! # Every load of a scale is of a float the host supplied

A per-tensor scale is one float. A scale per row is read only below `M`, one per column only below `N`: each such load
is entered by falling through the branch that tests its index. The visit's tile and the lane give the index, so what is
said here of each load's address serves the bytes it reads and their values too. -/
namespace Lachesis.Gemm.Defined.Scale
open Front Project Project.Defined Flow Flow.Barriers

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k i p : Nat}
local notation "X" => v.run t
local notation "S" => Trace.st (v.run t) k
local notation "Eₜ" => Prog.env (ℓ.prog program) t

theorem constant (all : Total (ℓ.prog program) runs v.name) {off w j d : Nat} {ds : List Nat} (mem : (p,off,w,ds) ∈ words)
    (hd : ds[j]? = some d) (live : k ≤ (runs t).length) (lo : p < (S).pc) (hi : (S).pc ≤ 1853) :
    (S).regs d = some (word ℓ (off+j*w) w) := by
  have ok := List.all_eq_true.mp loaded _ mem
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  have small := (by decide : ∀ z ∈ words, z.2.1 < 262144 ∧ z.2.2.2.Nodup) _ mem
  obtain ⟨n,lt,pc,_,keep⟩ := Interval.source (X) ok.2 (by rw [v.start]; rfl) live lo hi
  have here : n < (runs t).length := by omega
  have line : (Eₜ).code[((X).st n).pc]? = some (none,.ld .weak (.sp .param) w ds (.imm (262144+off))) := by
    rw [pc]; exact ok.1.1
  have can : Project.Ready Eₜ ((X).st n) :=
    progress_ld line ((X).unfaulted (v.start t) here.le line rfl) (n := 262144+off) rfl (Warp.slotAt.footprint ok.1.2)
  have real := can.valid ((X).step (List.getElem?_eq_getElem here))
  exact (keep d (List.mem_of_getElem? hd)).trans (v.loads (v.shown all t p) ok.1.1 ok.1.2 small.2 rfl
    (by rwa [List.getElem?_eq_getElem here]) here pc rfl hd small.1).1

/-- A float of an array that the host supplied. -/
theorem float (h : Host ℓ program a b c) {base n i : Nat} (al : base%4 = 0) (held : ∀ j < 4*n, Held ℓ program (base+j)) (lt : i < n) :
    base+4*i < 2^64 ∧ ((Eₜ).elems (.sp .global) 4 1 (base+4*i)).isSome := by
  have some' {m : Nat} (held : Held ℓ program m) : (ℓ.allocLoc 1 m).isSome := by
    unfold Held at held
    cases eq : ℓ.allocLoc 1 m with
    | none => simp [eq] at held
    | some _ => rfl
  have here (j : Nat) (hj : j < 4) : ((Eₜ).locate (.sp .global) 1 (base+4*i+j)).isSome := by
    rw [Nat.add_assoc]; exact Tiles.global (some' (held _ (by omega)))
  have first := some' (held (4*i) (by omega))
  refine ⟨?_,?_⟩
  · unfold KLaunch.allocLoc at first
    rw [ite_eq_left (Nat.mod_one _)] at first
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨⟨A,q⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some hl
    have := h.admits.2.2.2.2.1 A (List.fst_mem_of_mem_zipIdx mem)
    dsimp only at hit
    split at hit
    · omega
    cases hit
  have whole : ((Eₜ).locate (.sp .global) (4*1) (base+4*i)).isSome := by
    refine Tiles.global ?_
    unfold KLaunch.allocLoc at first ⊢
    rw [ite_eq_left (by omega)]
    rwa [ite_eq_left (Nat.mod_one _)] at first
  simp only [Env.elems,guard,whole,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine Front.mapM_isSome fun i' hi' => Front.mapM_isSome fun j hj => ?_
  have := List.mem_range.mp hi'
  rw [show base+4*i+i'*4+j = base+4*i+j by omega]
  exact here j (List.mem_range.mp hj)

theorem made {L : Type} {e : Env Nat L} {s z : State} {out : StepOut L} {o : AluOp} {d : Nat} {args : List (Src Nat)} {xs : List Nat}
    (run : Took e s (.alu o d args) out z) (vals : args.mapM (s.val e) = some xs) (det : o.unspec xs = none) :
    z.regs d = some (o.apply xs) := by
  obtain ⟨n,run⟩ := run
  simp only [Instr.step,vals,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Option.guard_eq_some'] at run
  obtain ⟨_,⟨_,made⟩,_,rfl⟩ := run
  have : n = o.apply xs := by simpa [AluOp.gives,det] using made
  simp [TState.set,TState.adv,this]

variable (all : Total (ℓ.prog program) runs v.name) (live : k ≤ (runs t).length)
  (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j)) (clean : ∀ j ≤ k, ((v.run t).st j).fault = false)

include all live good

omit good in
theorem size {d off w : Nat} (mem : (p,off,w,[d]) ∈ words) (lo : p < (S).pc) (hi : (S).pc ≤ 1853) : (S).regs d = some (word ℓ off w) := by
  simpa using constant v all mem (j := 0) rfl live lo hi

omit all in
/-- A register's expression at the line, its leaves known. -/
theorem value {d : Nat} {leaf : List Nat} {tm : Term} (ρ : Nat → Nat) (cert : resolve program.body [1852] (S).pc leaf 20 d = some tm)
    (free : windowVar ∉ leaf) (known : ∀ r ∈ leaf, (S).regs r = some (ρ r)) :
    (S).regs d = some (tm.eval fun x => if x = windowVar then (Eₜ).window else ρ x) :=
  resolve.sound (e := Eₜ) (x := X) (ρ := fun x => if x = windowVar then (Eₜ).window else ρ x) (by rw [v.start]; rfl) live good (Traffic.config h (u := t.1) (t := t.2)).small (ite_eq_left rfl) rfl
    (fun r hr => by rw [ite_eq_right (fun e : r = windowVar => free (e ▸ hr))]; exact known r hr) d tm cert

variable (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t .output) (at_ : v.Within t i k)
include sch role at_ clean

/-- What the visit computed at line 1235 is there until the last load: the row's place and address, the column's, the arrays
and whether there is a scale for each row. -/
theorem computed {z : Nat × Nat} (tile : Tile.mine ℓ t.1 (Tile.site v t i).1 (Tile.site v t i).2 = z) (lo : 1235 < (S).pc) (hi : (S).pc ≤ 1346) :
      (S).regs 929 = some (t.2.val%128) ∧ (S).regs 1046 = some (128*z.1+(t.2.val%128)) ∧
      (S).regs 1045 = some ((word ℓ 1280 8+4*(128*z.1+(t.2.val%128)))%2^64) ∧ (S).regs 1050 = some ((word ℓ 1296 8+4*(128*z.2+(t.2.val%128)))%2^64) ∧
      (S).regs 27 = some (word ℓ 1280 8) ∧ (S).regs 30 = some (word ℓ 1296 8) ∧ (S).regs 1037 = some (if word ℓ 1288 1 = 0 then 0 else 1) := by
  have held := Tile.holding (o := true) v all sch role at_.bound at_.lo at_.hi live (show _ < 1846 by omega)
  obtain ⟨hr,hq⟩ := Tile.small (o := true) v all sch role at_.bound (at_.lo.trans live)
  rw [tile] at held hr hq
  obtain ⟨j,lt,pc,_,keep⟩ := Interval.source (X) kept (by rw [v.start]; rfl) live lo hi
  have lj : j ≤ (runs t).length := by omega
  have valid := (good j lt).valid ((X).step (List.getElem?_eq_getElem (by omega : j < (runs t).length)))
  have frame := (effect valid (clean _ (by omega)) (by rw [pc]; exact branch)).1
  have same {d : Nat} (hd : d ∈ 193::234::pivots.map (·.1)) : ((X).st j).regs d = (S).regs d :=
    ((keep d hd).trans (frame d (by simp [Instr.dsts]))).symm
  have val {d leaf tm} (mem : (d,leaf,tm) ∈ pivots) (ρ : Nat → Nat) (known : ∀ r ∈ leaf, ((X).st j).regs r = some (ρ r)) :
      (S).regs d = some (tm.eval fun x => if x = windowVar then (Eₜ).window else ρ x) := by
    rw [← same (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.1)) mem)))]
    exact value v lj (fun i lt' => good i (by omega)) ρ (by rw [pc]; exact beq_iff_eq.mp (List.all_eq_true.mp resolved _ mem))
      ((by decide : ∀ z ∈ pivots, windowVar ∉ z.2.1) _ mem) known
  have h234 : ((X).st j).regs 234 = some z.2 := (same (by decide)).trans held.1
  have h193 : ((X).st j).regs 193 = some z.1 := (same (by decide)).trans held.2.1
  have h14 := Output.number14 v lj (t := t) (by omega) (by omega)
  have param {d off w p : Nat} (mem : (p,off,w,[d]) ∈ words) (lo : p < 1235) : ((X).st j).regs d = some (word ℓ off w) :=
    size v all lj mem (by omega) (by omega)
  have h26 := param (d := 26) (off := 1280) (w := 8) (p := 15) (by decide) (by decide)
  have h28 := param (d := 28) (off := 1288) (w := 1) (p := 17) (by decide) (by decide)
  have h29 := param (d := 29) (off := 1296) (w := 8) (p := 18) (by decide) (by decide)
  have tid : t.2.val < 256 := t.2.isLt.trans_eq (Scheduler.threads h)
  have fourteen := List.all_eq_true.mp lanes _ (List.mem_range.mpr tid)
  simp only [Bool.and_eq_true,beq_iff_eq] at fourteen
  have h928 : (S).regs 928 = some (t.2.val%128) := by
    rw [val (d := 928) (leaf := [14]) (tm := Scale.lane) (by decide) (fun _ => t.2.val) (by simp [h14]),← fourteen.1]
    rfl
  have h929 : (S).regs 929 = some (t.2.val%128) := by
    rw [val (d := 929) (leaf := [14]) (tm := .unary (.cvt 64 32 false) (.binary (.and 32) (.var 14) (.lit 127))) (by decide) (fun _ => t.2.val) (by simp [h14])]
    change some ((((t.2.val &&& 127)%2^32)%2^32)%2^64) = _
    rw [fourteen.2]
    congr 1
    omega
  have l : (t.2.val%128) < 128 := Nat.mod_lt _ (by decide)
  refine ⟨h929,?_,?_,?_,?_,?_,?_⟩
  · rw [val (d := 1046) (leaf := [193,928])
      (tm := .binary (.or 32) (.binary (.shl 32) (.var 193) (.lit 7)) (.unary (.cvt 32 64 false) (.var 928))) (by decide) (fun x => if x = 193 then z.1 else (t.2.val%128)) (by simp [h193,(same (d := 928) (by decide)).trans h928])]
    simp only [Term.eval]
    rw [shift (by decide) _ (by decide) (by simp [windowVar]; omega)]
    change some ((z.1*128 ||| ((t.2.val%128) % 2^64) % 2^32) % 2^32) = _
    rw [Nat.mod_eq_of_lt (show (t.2.val%128) < 2^64 by omega),Nat.mod_eq_of_lt (show (t.2.val%128) < 2^32 by omega),join l,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  · rw [val (d := 1045) (leaf := [193,928,26]) (tm := address 26 193 928) (by decide) (fun x => if x = 193 then z.1 else if x = 928 then (t.2.val%128) else word ℓ 1280 8)
      (by simp [h193,(same (d := 928) (by decide)).trans h928,h26]),address_eval (by simpa [windowVar] using l) (by simp [windowVar]; omega),Nat.mul_comm 128]
    rfl
  · rw [val (d := 1050) (leaf := [234,929,29]) (tm := address 29 234 929) (by decide) (fun x => if x = 234 then z.2 else if x = 929 then (t.2.val%128) else word ℓ 1296 8)
      (by simp [h234,(same (d := 929) (by decide)).trans h929,h29]),address_eval (by simpa [windowVar] using l) (by simp [windowVar]; omega),Nat.mul_comm 128]
    rfl
  · exact val (d := 27) (leaf := [26]) (tm := .unary .mov (.var 26)) (by decide) (fun _ => word ℓ 1280 8) (by simp [h26])
  · exact val (d := 30) (leaf := [29]) (tm := .unary .mov (.var 29)) (by decide) (fun _ => word ℓ 1296 8) (by simp [h29])
  rw [val (d := 1037) (leaf := [28]) (tm := flagOf 28) (by decide) (fun _ => word ℓ 1288 1) (by simp [h28])]
  have bit : word ℓ 1288 1 ≤ 1 := h.scales.1
  change some (if Cmp.ne.on 16 false (word ℓ 1288 1) 0 = true then 1 else 0) = _
  rcases (show word ℓ 1288 1 = 0 ∨ word ℓ 1288 1 = 1 by omega) with e|e <;> rw [e] <;> rfl

/-- Which loads a thread reaches tells whether each row, and each column, has a scale of its own. -/
theorem switches : (1236 ≤ (S).pc → (S).pc ≤ 1237 → word ℓ 1288 1 = 0) ∧ (1238 ≤ (S).pc → (S).pc ≤ 1334 → word ℓ 1288 1 = 1) ∧
    ((S).pc = 1346 → word ℓ 1304 1 = 1) := by
  have start : ((X).st 0).pc = 0 := by rw [v.start]; rfl
  have size' : 1346 < program.body.length := (List.getElem?_eq_some_iff.mp byColumn.1).choose
  obtain ⟨b₁,b₂,-⟩ := h.scales
  have row (lo : 1236 ≤ (S).pc) (hi : (S).pc ≤ 1334) := (computed v all live good clean sch role at_ rfl (by omega) (by omega)).2.2.2.2.2.2
  refine ⟨fun lo hi => ?_,fun lo hi => ?_,fun pc => ?_⟩
  · obtain ⟨m,hm,taken⟩ := Defined.gated.holds (e := Eₜ) arrayed.1 (x := X) start live good clean lo hi ((by decide : 1237 ≤ 1346).trans_lt size')
    rw [row lo (by omega)] at hm
    by_contra no
    rw [ite_eq_right no] at hm
    cases hm
    simp at taken
  · obtain ⟨m,hm,taken⟩ := Defined.gated.holds (e := Eₜ) arrayed.2.1 (x := X) start live good clean lo hi ((by decide : 1334 ≤ 1346).trans_lt size')
    rw [row (by omega) hi] at hm
    by_contra no
    rw [ite_eq_left (by omega)] at hm
    cases hm
    simp at taken
  obtain ⟨m,hm,taken⟩ := Defined.gated.holds (e := Eₜ) arrayed.2.2.1 (x := X) start live good clean (by omega) (by omega) size'
  have flag := value v live good (d := 1084) (leaf := [31]) (fun _ => word ℓ 1304 1) (by rw [pc]; exact arrayed.2.2.2) (by decide)
    (by simp [size v all live (d := 31) (off := 1304) (w := 1) (p := 20) (by decide) (by omega) (by omega)])
  by_contra no
  have zero : word ℓ 1304 1 = 0 := by omega
  rw [hm,zero] at flag
  cases flag
  exact taken.mpr rfl rfl

/-- At a row's guard and its load: the test says whether the row is one of the matrix. -/
theorem row_test {z : Nat × Nat} (tile : Tile.mine ℓ t.1 (Tile.site v t i).1 (Tile.site v t i).2 = z) {d : Nat} (mem : (p,d) ∈ rows)
    (pc : (S).pc = p ∨ (S).pc = p-1) : ∃ n, (S).regs d = some n ∧ (n = 0 ↔ 128*z.1+(t.2.val%128) < M ℓ) := by
  have low := (by decide : ∀ z ∈ rows, 1241 ≤ z.1 ∧ z.1 ≤ 1334 ∧ z.2 ≠ 1046) _ mem
  have code := List.all_eq_true.mp byRow _ mem
  have cert := List.all_eq_true.mp tested _ mem
  simp only [Bool.and_eq_true,beq_iff_eq] at code low
  dsimp only at cert
  obtain ⟨hr,-⟩ := Tile.small (o := true) v all sch role at_.bound (at_.lo.trans live)
  have l : (t.2.val%128) < 128 := Nat.mod_lt _ (by decide)
  have index := (computed v all live good clean sch role at_ tile (by omega) (by omega)).2.1
  rw [tile] at hr
  obtain ⟨q,before,near⟩ : ∃ q, q+1 = (if p = 1241 then 1239 else p-1) ∧ q = (if p = 1241 then 1238 else p-2) := ⟨_,by split <;> omega,rfl⟩
  have band : q+1 < p ∧ 1238 ≤ q := by split at before <;> omega
  rw [← before] at cert
  rw [← near] at code
  obtain ⟨j,lt,at',_,keep⟩ := Interval.source (X) cert (by rw [v.start]; rfl) live (by omega) (by omega)
  have valid := (good j lt).valid ((X).step (List.getElem?_eq_getElem (by omega : j < (runs t).length)))
  obtain ⟨frame,-,active⟩ := effect valid (clean _ (by omega)) (by rw [at']; exact code.2)
  have same : ((X).st j).regs 1046 = some (128*z.1+(t.2.val%128)) :=
    (frame 1046 (by simpa [Instr.dsts] using low.2.2.symm)).symm.trans ((keep 1046 (by simp)).symm.trans index)
  have h11 := size v all (by omega : j ≤ (runs t).length) (d := 11) (off := 4) (w := 4) (p := 1) (by decide) (by omega) (by omega)
  have := made (active rfl) (xs := [128*z.1+(t.2.val%128),M ℓ]) (by simp only [List.mapM_cons,List.mapM_nil,TState.val,same,h11]; rfl) rfl
  refine ⟨_,(keep d (by simp)).trans this,?_⟩
  rw [(signed (by omega) h.sizes.2.1).1]
  split <;> simp <;> omega

/-- At the column's guard and its load: whether the tile is one of the matrix, and the column. -/
theorem column_test {z : Nat × Nat} (tile : Tile.mine ℓ t.1 (Tile.site v t i).1 (Tile.site v t i).2 = z) (pc : (S).pc = 1345 ∨ (S).pc = 1346) :
    ∃ n, (S).regs 1090 = some n ∧ (n = 0 ↔ 128*z.1 < M ℓ ∧ 128*z.2+(t.2.val%128) < N ℓ) := by
  have held := Tile.holding (o := true) v all sch role at_.bound at_.lo at_.hi live (show _ < 1846 by omega)
  obtain ⟨hr,hq⟩ := Tile.small (o := true) v all sch role at_.bound (at_.lo.trans live)
  rw [tile] at held hr hq
  have h929 := (computed v all live good clean sch role at_ tile (by omega) (by omega)).1
  have param {d off w p : Nat} (mem : (p,off,w,[d]) ∈ words) (lo : p < 1345) := size v all live mem (by omega) (by omega)
  let ρ : Nat → Nat := fun x => if x = 193 then z.1 else if x = 234 then z.2 else if x = 929 then (t.2.val%128) else if x = 11 then M ℓ else N ℓ
  refine ⟨_,value v live good (d := 1090) (leaf := [193,234,929,11,12]) ρ (byColumn.2.2 _ (by simpa using pc)) (by decide) ?_,?_⟩
  · have h11 := param (d := 11) (off := 4) (w := 4) (p := 1) (by decide) (by decide)
    have h12 := constant v all (p := 2) (off := 8) (w := 4) (ds := [12,13]) (j := 0) (d := 12) (by decide) rfl live (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl)
    · exact held.2.1
    · exact held.1
    · exact h929
    · exact h11
    exact h12
  have := beyond_eval (ρ := fun x => if x = windowVar then (Eₜ).window else ρ x) (show t.2.val%128 < 128 from Nat.mod_lt _ (by decide)) (by change z.1*128 < _; omega)
    (by change z.2*128 < _; omega) h.sizes.2.1 h.sizes.2.2.2.1
  rw [Nat.mul_comm 128,Nat.mul_comm 128]
  exact this

omit all live good clean sch role at_ in
/-- Where the loads are. -/
theorem located {g : Guard Nat} {o : Strength Rd} {w : Nat} {ds : List Nat} {ad : Src Nat}
    (site : program.body[(S).pc]? = some (g,.ld o (.sp .global) w ds ad)) : (S).pc = 1236 ∨ (S).pc = 1337 ∨ (S).pc = 1346 ∨ ∃ d, ((S).pc,d) ∈ rows ∧
      1238 ≤ (S).pc ∧ (S).pc ≤ 1334 := by
  have spot := List.all_eq_true.mp only _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at spot
  rcases spot with ((e|e)|e)|e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  obtain ⟨⟨p,d⟩,mem,eq⟩ := List.mem_map.mp e
  have := (by decide : ∀ z ∈ rows, 1238 ≤ z.1 ∧ z.1 ≤ 1334) _ mem
  dsimp only at eq this
  subst eq
  exact .inr (.inr (.inr ⟨d,mem,this⟩))

/-- **A load of global memory is of one word inside an array of scales.** -/
theorem aimed {g : Guard Nat} {o : Strength Rd} {w : Nat} {ds : List Nat} {ad : Src Nat}
    (site : program.body[(S).pc]? = some (g,.ld o (.sp .global) w ds ad)) : w = 4 ∧ (∃ d, ds = [d]) ∧ ∃ x n m, (S).val Eₜ ad = some ((x+4*n)%2^64) ∧
      n < m ∧ (x = word ℓ 1280 8 ∧ m = scalesA ℓ ∨ x = word ℓ 1296 8 ∧ m = scalesB ℓ) := by
  have here {d x : Nat} (reg : (S).regs d = some x) (small : x < 2^64) : (S).val Eₜ (.disp d 64 0) = some x := by
    have := shifted (e := Eₜ) (off := 0) reg le_rfl small
    simpa using this
  have word_lt (off : Nat) : word ℓ off 8 < 2^64 := Nat.mod_lt _ (by decide)
  have sizes := h.sizes
  have one (n f : Nat) (pos : 0 < n) : 0 < if f = 1 then n else 1 := by split <;> omega
  have range : 1235 < (S).pc ∧ (S).pc ≤ 1346 := by rcases located v site with e|e|e|⟨_,_,e⟩ <;> omega
  obtain ⟨-,-,byrow,bycol,h27,h30,-⟩ := computed v all live good clean sch role at_ rfl range.1 range.2
  have flags := switches v all live good clean sch role at_
  have start : ((X).st 0).pc = 0 := by rw [v.start]; rfl
  have size' : 1346 < program.body.length := (List.getElem?_eq_some_iff.mp byColumn.1).choose
  rcases located v site with e|e|e|⟨d,mem,lo,hi⟩
  · rw [e,single.1] at site; cases site
    exact ⟨rfl,⟨_,rfl⟩,_,0,_,by rw [here h27 (word_lt _),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (word_lt _)],one _ _ (by omega),.inl ⟨rfl,rfl⟩⟩
  · rw [e,single.2] at site; cases site
    exact ⟨rfl,⟨_,rfl⟩,_,0,_,by rw [here h30 (word_lt _),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (word_lt _)],one _ _ (by omega),.inr ⟨rfl,rfl⟩⟩
  · obtain ⟨n,hn,test⟩ := column_test v all live good clean sch role at_ rfl (.inr e)
    obtain ⟨n',hn',zero⟩ := Defined.gated.holds (e := Eₜ) byColumn.2.1 (x := X) start live good clean e.ge e.le size'
    rw [e,byColumn.1] at site; cases site
    obtain rfl : n' = 0 := by simpa using zero
    cases hn.symm.trans hn'
    exact ⟨rfl,⟨_,rfl⟩,_,_,_,here bycol (Nat.mod_lt _ (by decide)),(test.mp rfl).2.trans_eq (ite_eq_left (flags.2.2 e)).symm,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨n,hn,test⟩ := row_test v all live good clean sch role at_ rfl mem (.inl rfl)
  obtain ⟨n',hn',zero⟩ := Defined.gated.holds (e := Eₜ) (x := X) (List.all_eq_true.mp through _ mem) start live good clean le_rfl le_rfl ((show (S).pc ≤ 1346 by omega).trans_lt size')
  have code := List.all_eq_true.mp byRow _ mem
  simp only [Bool.and_eq_true,beq_iff_eq] at code
  rw [code.1] at site; cases site
  obtain rfl : n' = 0 := by simpa using zero
  cases hn.symm.trans hn'
  exact ⟨rfl,⟨_,rfl⟩,_,_,_,here byrow (Nat.mod_lt _ (by decide)),(test.mp rfl).trans_eq (ite_eq_left (flags.2.1 lo hi)).symm,.inl ⟨rfl,rfl⟩⟩

omit at_ in
/-- Every load of a scale has a step. -/
theorem scales {g : Guard Nat} {o : Strength Rd} {w : Nat} {ds : List Nat} {a' : Src Nat} (entered : v.entry t ≤ k)
    (site : program.body[(S).pc]? = some (g,.ld o (.sp .global) w ds a')) : Can Eₜ (S) (.ld o (.sp .global) w ds a') := by
  have range : 1130 ≤ (S).pc ∧ (S).pc ≤ 1852 := by rcases located v site with e|e|e|⟨_,_,e⟩ <;> omega
  obtain ⟨i,at_⟩ := v.within role entered live range.1 range.2
  obtain ⟨rfl,⟨d,rfl⟩,x,n,m,val,lt,base⟩ := aimed v all live good clean sch role at_ site
  obtain ⟨-,-,al,al'⟩ := h.scales
  obtain ⟨-,-,-,-,ha,hb⟩ := h.inputs
  have f : x+4*n < 2^64 ∧ ((Eₜ).elems (.sp .global) 4 1 (x+4*n)).isSome := by
    rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact float h al ha lt
    exact float h al' hb lt
  rw [Nat.mod_eq_of_lt f.1] at val
  exact Barriers.Operands.load val f.2

end Lachesis.Gemm.Defined.Scale
