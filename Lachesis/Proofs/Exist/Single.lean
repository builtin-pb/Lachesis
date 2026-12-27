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

theorem cancel {a mb cm told pick}
    (h : Instr.step env s told pick (.tryCancel a mb cm) = some (r,z)) :
    ∃ told, Accepted d M fail s (Instr.step env s told (.all fail) (.tryCancel a mb cm)) := by
  obtain ⟨⟨r,z⟩,h⟩ := Option.isSome_iff_exists.1
    ((Instr.step_free (i := .tryCancel a mb cm) rfl told told pick (.all fail)).symm.trans (by rw [h]; rfl))
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,ha,_,hm,_,hu,_⟩ := h
  apply retell (told := told)
  simp only [Instr.step,ha,hm,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  refine units Prod.snd (by simpa using List.nodup_range') (fun v w x e => by simp only [e]) (fun n e => by cases e; rfl)
    ⟨rfl,rfl⟩ hu ?_
  · rintro ⟨⟨w,ad⟩,j⟩ _ bs hb N
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨_,hx,la,hd,_,hy,lm,hs,rfl⟩ := hb
    obtain ⟨v,hv⟩ := Mem.read_exists d (N.put la (.num fail)) lm
    refine ⟨fun _ _ => v,?_⟩
    simp only [hx,hy,hd,hs,Option.bind_some,Option.some.injEq,exists_eq_left']
    exact ⟨okWrite rfl rfl,okRead hv rfl rfl,trivial⟩

private theorem bind_of {A B : Type} {o : Option A} {a : A} {f : A → Option B} (h : o = some a) : o.bind f = f a := by rw [h]; rfl

/-- The end of a bulk copy's step, no map read. -/
private theorem bulk_end {δ : Type} {ds : List δ} (hne : ds ≠ []) {copy copy' : Option (List (List (Access L Nat .unit)))} {alt} {o : AsyncOp} {z : TState R}
    (h : copy = copy') : (do
      guard ((copy.isSome ∨ (none : Option (List L)).isSome) ∧ ds ≠ [])
      let us := copy.getD alt
      let r : StepOut L := ⟨[us.map fun _ => .issue o],us⟩
      pure (if copy.isSome then r else r.fail,z) : Option (StepOut L × TState R)) =
        copy'.bind fun us => some (⟨[us.map fun _ => .issue o],us⟩,z) := by
  subst h
  rcases copy with _ | _ | _ <;> simp [guard,hne,List.replicate_succ]

set_option maxHeartbeats 1300000 in
/-- `nomap`: the copy reads no map in memory, its map, if a tile's, being one the launch places (`Env.tmap`). -/
theorem bulk {dw sw dst src sz mb cm g told pick}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r,z))
    (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b, x.op.operand? ≠ some (.map b)) :
    ∃ told, Accepted d M fail s (Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g)) := by
  have reads {m} := Front.bulk_reads_map (m := m) h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,g1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,g2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lm,hlm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cm',hcm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hg,_⟩ := Option.bind_eq_some_iff.mp h
  clear h
  cases lm with
  | some l =>
    exfalso
    have on : (∀ k, sz ≠ .bytes k) ∧ env.tmap (if sw = .sp .global then b else a) = none := by
      by_contra no
      rw [if_neg] at hlm
      · cases hlm
      · exact fun on => no ⟨by rintro k rfl; simp at on,by simpa using (Bool.and_eq_true_iff.1 on).2⟩
    obtain ⟨ne,first⟩ := reads on.1 (by split <;> assumption) on.2
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_,_,rfl⟩ := first u hu
    exact nomap _ hu _ List.mem_cons_self _ rfl
  | none =>
  simp only [Option.guard_eq_some',Option.isSome_none,Bool.false_eq_true,or_false] at hg
  obtain ⟨hg,hne⟩ := hg
  obtain ⟨us,hc⟩ := Option.isSome_iff_exists.1 hg
  obtain ⟨ps,hps,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨ls,hls,hu⟩ := Option.bind_eq_some_iff.mp hc
  clear hg hc reads nomap
  have made (unit) : Instr.step env s ⟨told.own,unit,told.ins⟩ pick (.cpBulk dw sw dst src sz mb cm g) = _ :=
    (bind_of ha).trans ((bind_of hb).trans ((bind_of hm).trans ((bind_of hx).trans ((bind_of g1).trans ((bind_of g2).trans
      ((bind_of hlm).trans ((bind_of hcm).trans (bulk_end hne ((bind_of hps).trans (bind_of hls))))))))))
  apply retell (told := told)
  simp only [made]
  simp only [Option.toList_none,List.map_nil,List.nil_append,List.length_nil,Option.bind_eq_bind,Option.pure_def] at hu ⊢
  refine units Prod.snd (by simpa using List.nodup_range') (fun v w x e => by simp only [e]) (fun n e => by split at e <;> cases e)
    ⟨rfl,rfl⟩ hu ?_
  · rintro ⟨⟨w,ad⟩,j⟩ _ bs hb N
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨ld,hld,lf,hlf,sg,hsg,rfl⟩ := hb
    obtain ⟨v,hv⟩ := Mem.read_exists d N ls
    cases m with
    | none =>
      refine ⟨fun _ _ => v,?_⟩
      simp only [hld,hlf,Option.bind_some,Option.mapM_none,Option.pure_def,Option.some.injEq,exists_eq_left',Option.toList_none,List.append_nil]
      split
      · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩
      · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩
    | some m =>
      simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff,Option.bind_eq_some_iff] at hsg
      obtain ⟨_,⟨n,hn,hsg⟩,-⟩ := hsg
      cases g <;> simp only [Bool.false_eq_true,ite_true,ite_false,Option.bind_some,Option.bind_eq_some_iff] at hsg
      case' false => obtain ⟨lm,hlm,-⟩ := hsg
      case' true => obtain ⟨_,_,_,_,_,_,lm,hlm,-⟩ := hsg
      all_goals
        obtain ⟨u,hu⟩ := Mem.read_exists d (if lf.isEmpty then N.put ld v else (N.put ld v).put lf (.num 0)) lm
        refine ⟨fun _ i => if i = 1 then v else u,?_⟩
        simp only [*,Bool.false_eq_true,ite_true,ite_false,Option.bind_some,Option.mapM_some,Option.map_eq_map,Option.map_some,
          Option.some.injEq,exists_eq_left',Option.toList_some]
        by_cases h : lf.isEmpty <;> simp only [h,ite_true,Bool.false_eq_true,ite_false,List.append_nil] at hu ⊢
        · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okRead hu rfl rfl,trivial⟩
        · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,okRead hu rfl rfl,trivial⟩

/-! ## Bulk reductions

The source is read first, then each destination element at its own update. -/

set_option maxHeartbeats 700000 in
theorem reduce {dst src k o n told pick}
    (h : Instr.step env s told pick (.cpReduce dst src k o n) = some (r,z)) :
    ∃ told, Accepted d M fail s (Instr.step env s told pick (.cpReduce dst src k o n)) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨sz,ha,_,hg,_,hd,ld,hld,_,hs,ls,hls,_⟩ := h
  obtain ⟨v,hv⟩ := Mem.read_exists d M ls
  let elt (j : Nat) (u : Val) : Access L Nat .unit := ⟨(ld.drop (n * j)).take n,
    .rmw (.strong (.relaxed,.relaxed) .sys) (.atom o [(v.part (8 * n) j).getD 0] n) none u⟩
  obtain ⟨T,-,hscan⟩ := inTurn (d := d) (M := M) (u := id) (xs := List.range (sz % 2 ^ 32 / n)) (P := fun _ _ => True)
    (es := fun j u => [effect (fun _ => .num 0) (elt j u)]) (by simp [List.nodup_range]) fun j _ N => by
      obtain ⟨u,hu⟩ := Mem.read_exists d N ((ld.drop (n*j)).take n)
      exact ⟨u,trivial,okRead hu rfl rfl,trivial⟩
  refine ⟨⟨told.own,fun _ j => if j = 0 then v else T (j-1),told.ins⟩,?_⟩
  simp only [Instr.step,ha,hg,hd,hld,hs,hls,Option.bind_eq_bind,Option.bind_some,Option.pure_def,ite_true,
    Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
  refine ⟨?_,rfl,rfl,by simp⟩
  let first : Access L Nat .unit := ⟨ls,.read .weak (.feed .src) v⟩
  let rest := (List.range (sz % 2 ^ 32 / n)).map fun j => elt j (T j)
  have tier : ∀ b ∈ rest, Real.tier b = 1 := by
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hb
    rfl
  change Scan d M (unitSteps ([first] ++ rest) ++ [] ++ [])
  rw [List.append_nil,List.append_nil,grouped (by simp [first,Real.tier]) tier (.inl rfl)]
  have same (src) : rest.map (effect src) = (List.range (sz % 2 ^ 32 / n)).flatMap fun j => [effect (fun _ => .num 0) (elt j (T j))] := by
    rw [← List.map_eq_flatMap,List.map_map]
    rfl
  exact ⟨okRead hv rfl rfl,(same _).symm ▸ hscan⟩

/-! ## An independent line, told again

The line keeps its picks, and is told the actual values. One-shot queries may fail. A group completion marker itself
makes no read. -/

variable {g : Guard R} {i : Instr R}

private theorem async {dst src k n told pick}
    (h : Instr.step env s told pick (.cpAsync dst src k n) = some (r,z)) :
    ∃ told, Accepted d M fail s (Instr.step env s told pick (.cpAsync dst src k n)) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨n,hn,_,hbound,_,hd,_,hld,_,hs,h⟩ := h
  split at h
  · rename_i hz
    refine ⟨told,?_⟩
    simp only [Instr.step,hn,hbound,hd,hld,hs,hz,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Accepted,ite_true,List.nil_append]
    refine ⟨?_,rfl,rfl,by simp⟩
    split
    · exact ⟨okWrite rfl rfl,trivial⟩
    · trivial
  · rename_i hnz
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ls,he,_⟩ := h
    obtain ⟨v,hv⟩ := Mem.read_exists d M ls
    refine ⟨.all v,?_⟩
    simp only [Instr.step,hn,hbound,hd,hld,hs,hnz,he,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Accepted,ite_false]
    refine ⟨?_,rfl,rfl,by simp⟩
    split
    · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩
    · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩

/-- `total`: whatever numbers a reduction finds, it has a result. -/
private theorem multimem {k m a op told pick}
    (total : ∀ sem o d, op = .ldReduce sem o d → ∀ xs, xs ≠ [] → (∀ x ∈ xs, x < 2 ^ (8 * k)) → ∃ n < 2 ^ (8 * k), o.gives xs n = true)
    (h : Instr.step env s told pick (.multimem k m a op) = some (r,z)) :
    ∃ told pick, Accepted d M fail s (Instr.step env s told pick (.multimem k m a op)) := by
  obtain ⟨n,ha,some_,hx⟩ : ∃ n, s.val env a = some n ∧ (env.multi.filterMap fun f => ({ env with locate := fun _ => f } : Env R L).elems (.sp .global) k m n).flatMap (·.zipIdx) ≠ [] ∧
      ∀ x, (∃ sem, op = .st sem x) ∨ (∃ sem o, op = .red sem o x) → ∃ y, s.val env x = some y := by
    cases op <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h <;>
      obtain ⟨n,ha,_,some_,y,hy,-⟩ := h <;> refine ⟨n,ha,some_,?_⟩ <;> rintro _ (⟨_,e⟩ | ⟨_,_,e⟩) <;> cases e <;> exact ⟨y,hy⟩
  generalize els : (env.multi.filterMap fun f => ({ env with locate := fun _ => f } : Env R L).elems (.sp .global) k m n).flatMap (·.zipIdx) = ls at some_
  have scan (act : Nat → Val → Op Empty .thread) (ok : ∀ i, (∀ v, (act i v).rv? = none ∨ (act i v).rv? = some v) ∧ ∀ v, (act i v).blocks = false) :
      ∃ v : Nat → Val, Serial d M ⟨[ls.zipIdx.map fun ((l,i),j) => .acc ⟨l,act i (v j)⟩],[]⟩ := by
    obtain ⟨v,-,h⟩ := inTurn (d := d) (M := M) (u := Prod.snd) (xs := ls.zipIdx) (P := fun _ _ => True)
      (es := fun ((l,i),_) v => [effect Empty.elim (⟨l,act i v⟩ : Access L Empty .thread)])
      (by simpa using List.nodup_range') fun x _ N => by
        obtain ⟨v,hv⟩ := Mem.read_exists d N x.1.1
        exact ⟨v,trivial,((ok x.1.2).1 v).elim (okWrite · ((ok _).2 v)) (okRead hv · ((ok _).2 v)),trivial⟩
    refine ⟨v,?_⟩
    simpa [Serial,steps,List.filterMap_map,List.flatMap_singleton',← List.map_eq_flatMap,Function.comp_def,ownStep] using h
  cases op with
  | st sem y =>
    obtain ⟨x,hx⟩ := hx y (.inl ⟨_,rfl⟩)
    obtain ⟨v,hv⟩ := scan (fun i _ => .write sem (bits x (8 * k * i) (8 * k))) fun _ => ⟨fun _ => .inl rfl,fun _ => rfl⟩
    refine ⟨⟨v,told.unit,told.ins⟩,pick,?_⟩
    simp only [Instr.step,ha,els,some_,hx,guard_true,ne_eq,not_false_eq_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨hv,rfl,rfl,by simp⟩
  | red sem o y =>
    obtain ⟨x,hx⟩ := hx y (.inr ⟨_,_,rfl⟩)
    obtain ⟨v,hv⟩ := scan (fun i v => .rmw sem (.atom (.alu o) [bits x (8 * k * i) (8 * k)] k) none v) fun _ => ⟨fun _ => .inr rfl,fun _ => rfl⟩
    refine ⟨⟨v,told.unit,told.ins⟩,pick,?_⟩
    simp only [Instr.step,ha,els,some_,hx,guard_true,ne_eq,not_false_eq_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨hv,rfl,rfl,by simp⟩
  | ldReduce sem o e =>
    obtain ⟨v,hv⟩ := scan (fun _ v => .read sem .ret v) fun _ => ⟨fun _ => .inr rfl,fun _ => rfl⟩
    -- every element is there, once in each memory
    have here {i} (hi : i < m) : ls.zipIdx.filter (·.1.2 = i) ≠ [] := by
      obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ some_
      rw [← els] at hq
      obtain ⟨fps,hf,-⟩ := List.mem_flatMap.1 hq
      obtain ⟨f,-,he⟩ := List.mem_filterMap.1 hf
      have len := elems_length he
      have mem : (fps[i],i) ∈ ls := els ▸ List.mem_flatMap.2 ⟨fps,hf,List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem (len ▸ hi))⟩
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 mem
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mk_mem_zipIdx_iff_getElem?.2 hj,by simp⟩)
    let found (i : Nat) := (ls.zipIdx.filter (·.1.2 = i)).map fun (_,j) => (v j).loaded k 0
    choose w small gives using fun (i : Fin m) => total _ _ _ rfl (found i) (by simpa [found] using here i.2) fun x hx => by
      obtain ⟨_,-,rfl⟩ := List.mem_map.1 hx
      dsimp only
      cases v _ <;> first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _
    have small' : ∀ y ∈ List.ofFn w, y < 2 ^ (8 * k) := by simpa [List.mem_ofFn] using small
    let y := (List.ofFn w).foldr (fun w n => w + 2 ^ (8 * k) * n) 0
    have fits : y % 2 ^ (8 * k * m) = y := Nat.mod_eq_of_lt (by simpa using Realizable.pack_lt (8 * k) (List.ofFn w) small')
    have ok : ((List.range m).all fun i => o.gives ((ls.zipIdx.filter (·.1.2 = i)).map fun (_,j) => (v j).loaded k (if j = ls.length then y else 0)) (bits y (8 * k * i) (8 * k))) = true := by
      rw [List.all_eq_true]
      intro i hi
      have hi := List.mem_range.1 hi
      rw [Realizable.slice (8 * k) (List.ofFn w) small' i (w ⟨i,hi⟩) (by simp [hi])]
      convert gives ⟨i,hi⟩ using 2
      refine List.map_congr_left fun p hp => ?_
      dsimp only
      rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hp).1)).1)]
    refine ⟨⟨v,told.unit,told.ins⟩,⟨fun j => if j = ls.length then y else 0,pick.approx⟩,?_⟩
    simp only [Instr.step,ha,els,some_,fits,ok,guard_true,ne_eq,not_false_eq_true,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨hv,rfl,rfl,by simp⟩

set_option maxHeartbeats 1800000 in
/-- `nomap`: the step reads no map in memory. -/
theorem active {told pick}
    (total : env.multi ≠ [] → ∀ k m a sem o d, i = .multimem k m a (.ldReduce sem o d) → ∀ xs, xs ≠ [] → (∀ x ∈ xs, x < 2 ^ (8 * k)) → ∃ n < 2 ^ (8 * k), o.gives xs n = true)
    (hi : independent i) (h : Instr.step env s told pick i = some (r,z))
    (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b, x.op.operand? ≠ some (.map b)) :
    ∃ told pick, Accepted d M fail s (Instr.step env s told pick i) := by
  cases i <;> try cases hi
  case multimem k m a op => exact multimem (fun sem o d e => total (multimem_read h).1 k m a sem o d (e ▸ rfl)) h
  case cpBulk => exact (bulk h nomap).imp fun _ h => ⟨_,h⟩
  case cpAsync => exact (async h).imp fun _ h => ⟨_,h⟩
  case cpReduce => exact (reduce h).imp fun _ h => ⟨_,h⟩
  case tryCancel => exact (cancel h).imp fun _ h => ⟨_,h⟩
  case launchDependents => exact ⟨told,.all 1,trivial,rfl,rfl,by simp,by simp,by simp [Pick.all]⟩
  case mma => exact (product h).imp fun _ h => ⟨_,h⟩
  case tcCp => exact (tcCp h).imp fun _ h => ⟨_,h⟩
  case ld | ldNc =>
    simp only [Instr.step] at h ⊢
    exact (load h (fun _ _ hv => ⟨_,rfl,okRead hv rfl rfl,rfl⟩)).imp fun _ h => ⟨_,h⟩
  case atom | mbInval | arrive | mbTx | test =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    cases_type* Exists And
    obtain ⟨v,hv⟩ := Mem.read_exists d M ‹List L›
    refine ⟨.all v,pick,?_⟩
    simp only [*,Instr.step,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case red sem sp k m o a srcs =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,ys,hs,_,hu,_⟩ := h
    obtain ⟨v,hscan⟩ := reduction (d := d) (M := M) k sem o (fun i => ys.map (bits · (8*k*i) (8*k))) ls
    refine ⟨⟨v,told.unit,told.ins⟩,pick,?_⟩
    simp only [Instr.step,ha,he,hs,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨hscan,rfl,rfl,by simp⟩
  case commit =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,ha,_,hcm,_,hg,_,hu,_⟩ := h
    refine Exists.imp (fun _ h => ⟨pick,h⟩) (retell (told := told) ?_)
    simp only [Instr.step,ha,hcm,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    refine units Prod.snd (by simpa using List.nodup_range') (fun v w x e => by simp only [e]) nofun ⟨rfl,rfl⟩ hu ?_
    · rintro ⟨⟨w,ad⟩,j⟩ _ bs hb N
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
      obtain ⟨_,hx,ls,he,rfl⟩ := hb
      obtain ⟨v,hv⟩ := Mem.read_exists d N ls
      refine ⟨fun _ _ => v,?_⟩
      simp only [hx,he,Option.bind_some,Option.some.injEq,exists_eq_left']
      exact ⟨okRead hv rfl rfl,trivial⟩
  case cpArrive inc mb =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_⟩ := h
    obtain ⟨w,hs⟩ := Mem.read_exists d M ls
    obtain ⟨v,hv⟩ := Mem.read_exists d (M.put ls (((Upd.mb 0 (-1)).eval w).getD w)) ls
    refine ⟨⟨fun _ => v,fun _ _ => w,told.ins⟩,pick,?_⟩
    cases inc <;>
      simp only [Instr.step,ha,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted,
        Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨⟨okRead hs rfl rfl,trivial⟩,rfl,rfl,by simp⟩
    · exact ⟨⟨okRead hs rfl rfl,okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case redAsync sem k o a b mb =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,y,hb,x,hx,lm,hlm,_⟩ := h
    obtain ⟨u,hu⟩ := Mem.read_exists d M ls
    cases lm with
    | none =>
      refine ⟨.all u,pick,?_⟩
      simp only [Instr.step,ha,he,hb,hx,hlm,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
      exact ⟨⟨okRead hu rfl rfl,trivial⟩,rfl,rfl,by simp⟩
    | some lm =>
      obtain ⟨v,hv⟩ := Mem.read_exists d (M.put ls (((Upd.atom o [y % 2 ^ (8 * k)] k).eval u).getD u)) lm
      refine ⟨⟨told.own,fun _ j => if j = 0 then u else v,told.ins⟩,pick,?_⟩
      simp only [Instr.step,ha,he,hb,hx,hlm,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
      exact ⟨⟨okRead hu rfl rfl,okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case stAsync k a xs mb =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,hq,_,hg,ls,hls,ys,hys,lm,hlm,_⟩ := h
    obtain ⟨v,hv⟩ := signalled (d := d) (M := M) (ls.zip ys) k lm (.mb 0 (-((k * xs.length : Nat) : Int))) rfl
    refine ⟨.all v,pick,?_⟩
    simp only [Instr.step,ha,hq,hg,hls,hys,hlm,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨issues (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using hv),rfl,rfl,by simp⟩
  case tmapReplace w a f v =>
    have l : ∃ l, (∃ n, s.val env a = some n ∧ env.bytes w 128 128 n = some l) := by
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨n,ha,l,hl,_⟩ := h
      exact ⟨l,n,ha,hl⟩
    obtain ⟨l,n,ha,hl⟩ := l
    obtain ⟨x,hx⟩ := Mem.read_exists d M l
    obtain ⟨pick',r',z',h'⟩ := Instr.step_told (by simp) h (.all x)
    refine ⟨.all x,pick',?_⟩
    rw [h']
    simp only [Instr.step,ha,hl,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,exists_eq_left'] at h'
    obtain ⟨_,_,_,_,h'⟩ := h'
    cases h'
    exact ⟨⟨okRead hx rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  all_goals
    refine ⟨told,pick,?_⟩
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
    have hc := registerClocks Prod.fst (fun p => bits v (p.2 * w) w) ds.zipIdx s
    exact ⟨trivial,hc.1,hc.2,by simp⟩
  case brx =>
    obtain ⟨_,_,rfl,rfl⟩ := h
    split <;> exact ⟨trivial,rfl,rfl,by simp [StepOut.fail]⟩
  all_goals
    cases_type* And Exists
    subst_vars
    exact ⟨trivial,rfl,rfl,by simp⟩

/-- Keep the step equation so a caller can track the register state it leaves even when an instruction issues no
events. -/
theorem accepted (line : env.code[s.pc]? = some (g,i))
    (hg : g.eval env s = some true) {told pick}
    (hq : Accepted d M fail s (Instr.step env s told pick i)) :
    ∃ r' z', Instr.step env s told pick i = some (r',z') ∧
      Valid env s r' z' ∧ Serial d M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r'.own.flatten) ∧
      (∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = fail) ∧ Ev.launchDependents false ∉ r'.own.flatten := by
  cases he : Instr.step env s told pick i with
  | none => rw [he] at hq; cases hq
  | some p =>
    obtain ⟨r',z'⟩ := p
    rw [he] at hq
    refine ⟨r',z',rfl,?_,hq⟩
    unfold Valid
    rw [line]
    exact ⟨told,pick,by simp [step,hg,he]⟩

/-- A valid independent step can be taken again on the current serial
memory. It advances neither clock and answers cancellations with failure. -/
theorem replay (d : L → Space) (M : Mem L) (fail : Nat)
    (total : env.multi ≠ [] → ∀ k m a sem o d, i = .multimem k m a (.ldReduce sem o d) → ∀ xs, xs ≠ [] → (∀ x ∈ xs, x < 2 ^ (8 * k)) → ∃ n < 2 ^ (8 * k), o.gives xs n = true)
    (line : env.code[s.pc]? = some (g,i))
    (off : g.eval env s = some false ∨ independent i)
    (h : Valid env s r z)
    (nomap : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b, x.op.operand? ≠ some (.map b)) :
    ∃ r' z', Valid env s r' z' ∧ Serial d M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧
      (∀ l o y, Ev.meet l o y ∉ r'.own.flatten) ∧
      (∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = fail) ∧ Ev.launchDependents false ∉ r'.own.flatten := by
  have h' := h
  unfold Valid at h
  rw [line] at h
  rcases post_of_step h with ⟨hg,_,_,h⟩ | ⟨hg,rfl,rfl⟩
  · obtain ⟨_,_,hq⟩ := active (d := d) (M := M) (fail := fail) total (off.resolve_left (by simp [hg])) h nomap
    obtain ⟨r',z',_,taken⟩ := accepted line hg hq
    exact ⟨r',z',taken⟩
  · exact ⟨_,_,h',trivial,rfl,rfl,by simp⟩

end Lachesis.Exist.Single
