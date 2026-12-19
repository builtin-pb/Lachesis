import Proofs.Exist.LaneAlloc
import Proofs.Kit.Realizable.Products

/-!
# Preparing a lane at a rendezvous

The CTA barrier's name is already bounded and its successful count check
fixes the target. In a synchronous product, recompute the result using the
registers actually supplied.
-/

namespace Lachesis.Exist.Lane

open Front
open Realizable (sync_words)

variable {Th Cta Clu L R : Type} [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R}

section Operands

variable {env : Env R L} {s : TState R}
  {r : StepOut L} {z : TState R} {M : Mem L} {ins : Offers}

theorem barrier {b n f id k count} (hf : f = .sync ∨ f = .arrive)
    (line : Live env s (.bar b n f))
    (hb : s.barId env b = some id) (hn : s.val env n = some k)
    (hc : env.barCount (k % 2 ^ 32) (f != .arrive) = some count) :
    Prepared P env s (.bar b n f) id.val ins M := by
  have hi : (⟨id.val % 16,Nat.mod_lt _ (by decide)⟩ : Fin 16) = id :=
    Fin.ext (Nat.mod_eq_of_lt id.isLt)
  have he : Realizable.Batch.target env.ctaSize (k % 2 ^ 32) = count := by
    unfold Env.barCount at hc
    unfold Realizable.Batch.target
    split_ifs at hc ⊢ <;> simp_all only [Option.some.injEq]
  apply posted false
  intro a w
  simp only [duty,hn,Option.getD_some,hi,he,Tail]
  intro u v
  refine reply line (fullMask rfl) ((ins,a,w),u,v) (s' := some s) ?_ ?_ ?_
  · rcases hf with rfl | rfl <;>
      simp only [Instr.step,hb,hn,hc,Option.bind_eq_bind,Option.bind_some,Option.pure_def,check]
  · cases f != .arrive <;> simp [Quiet,barEvs]
  · rintro _ ⟨⟩
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 500000 in
theorem product {m k a b acc sat ds as_ bs cs mt ws}
    (line : Live env s (.mmaSync m k a b acc sat ds as_ bs cs))
    (h : Instr.step env s (.mmaSync m k a b acc sat ds as_ bs cs) (mt,ws) = some (r,z)) :
    ∃ x, legal env s x (.mmaSync m k a b acc sat ds as_ bs cs) ∧
      ∀ ins (M : Mem L), Prepared P env s (.mmaSync m k a b acc sat ds as_ bs cs) x ins M := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨f,hf,_,⟨hd,ha,hb,hc,_⟩,xs,hxs,_,_,ys,hys,_⟩ := h
  have he : (Numerics.Key.sync a b acc m k sat env.arch).check = .ok f := by
    cases ho : (Numerics.Key.sync a b acc m k sat env.arch).check <;> simp [ho,Except.toOption] at hf
    rw [hf]
  refine ⟨ys.foldr (fun x y => bits x 0 (max 32 a.bits) + 2 ^ (max 32 a.bits) * y) 0,trivial,?_⟩
  intro ins M
  obtain ⟨ws',hlen,hbound,hok⟩ := sync_words env he xs ins
  have hg := (Option.guard_eq_some' (p := ds.length = m * acc.bits / (4 * max 32 acc.bits) ∧
      as_.length = m * k * a.bits / (32 * max 32 a.bits) ∧ bs.length = k * a.bits / (4 * max 32 a.bits) ∧
      cs.length = m * acc.bits / (4 * max 32 acc.bits) ∧
      ws'.length = m / 4 ∧ ∀ v ∈ ws', v < 2 ^ acc.bits) ()).mpr ⟨hd,ha,hb,hc,hlen,hbound⟩
  have hg' := (Option.guard_eq_some' ()).mpr hok
  let outs := (ws'.toChunks (max 32 acc.bits / acc.bits)).map fun vs => vs.foldr (fun v hi => cat acc.bits hi v) 0
  let next := (mmaSyncOuts env m (.sync a b acc m k sat env.arch) (f [] []) xs ins).map fun _ =>
    (ds.zip outs).foldl (fun t p => t.set p.1 p.2) s
  apply posted false
  intro a w
  apply instant
  refine reply line (fullMask rfl) ((ins,a,w),ws') (s' := next) ?_ (by simp [Quiet]) ?_
  · simp only [Instr.step,hf,hg,hxs,hg',hys,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intro z hz
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact Single.registerClocks Prod.fst Prod.snd (ds.zip outs) s

end Operands

/-! ## Tensor Memory work before the rendezvous

The unit is determined as soon as the lane arrives. Its reads see the
memory of that arrival and its writes can change only cells. Even a
failed meeting includes the same unit. -/

variable {t : Th} {s : TState R} {M : Mem L} {ins : Offers}

private theorem issue {env : Env R L} {i : Instr R} {x : Nat} {z : TState R}
    {tag : AsyncOp} {u : List (Access L Nat .unit)}
    (line : Live env s i) (mask : i.mask = some (.imm full))
    (arg : check env x ins i = ArgOk x ins) (action : duty env s x i = .immediate)
    (time : z.meets = s.meets ∧ z.clu = s.clu + tick i) (tagged : ∀ n, tag ≠ .tryCancel n)
    (make : ∀ a w, ∃ q : Choice i,
      Instr.step env s i q = tcIssue env s i x (ins,a,w) tag u z)
    (sorted : unitSteps u = u.map (effect (unitRead u)))
    (scan : Scan P.space M (u.map (effect (unitRead u))))
    (cells : ∀ b ∈ u, ∀ l ∈ b.fp, Cell P l) :
    Prepared P env s i x ins M := by
  have keep := keeps (M := M) (es := unitSteps u) (Q := fun l => ¬ Cell P l) (by
    intro e he _
    rw [sorted] at he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact fun l hl h => h (cells b hb l hl))
  have stages' (ys : List (List (Ev L))) :
      stages ⟨[.issue tag] :: ys,[u]⟩ = [unitSteps u] ++ rows ys := by
    simp [stages,rows,ownStep]
  refine ⟨[unitSteps u],by simpa [sorted] using scan,
    by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using keep,?_⟩
  rw [arg]
  split
  · rename_i yes
    refine ⟨false,fun a w => ?_⟩
    rw [action]
    apply instant
    obtain ⟨q,hq⟩ := make a w
    simp [tcIssue,meetStep,mask,TState.val,guard,full,yes] at hq
    refine ⟨_,_,⟨line q hq,?_,?_,stages' _,⟨[[.issue tag]],rfl,by simp [Clean],rfl⟩⟩,.inr ⟨congrArg (· + 1) time.1,time.2⟩⟩
    · simp [syncEvs,meetEv]
    · simp [syncEvs,meetEv,fun n => Ne.symm (tagged n)]
  · rename_i no
    obtain ⟨q,hq⟩ := make .leftover .leftover
    simp [tcIssue,meetStep,mask,TState.val,guard,full,no] at hq
    refine ⟨_,_,⟨line q hq,?_,?_,stages' _,⟨[[.issue tag]],rfl,by simp [Clean],rfl⟩⟩,rfl,rfl⟩
    · simp [meetEv]
    · simp [meetEv,fun n => Ne.symm (tagged n)]

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

omit [DecidableEq L] in
private theorem tcCells (geo : Fit P) {sh a h n ls}
    (e : (P.env t).tcCells sh n a h = some ls) :
    ls.length = n ∧ ∀ l ∈ ls, Cell P l := by
  unfold Env.tcCells at e
  refine ⟨(mapM_getElem? e).1.trans List.length_range,fun l hl => ?_⟩
  obtain ⟨i,_,hi⟩ := mapM_mem e l hl
  dsimp only at hi
  split at hi
  · exact (geo.locate _ _ _ _ hi).2 rfl
  · cases hi

theorem loadCells (geo : Fit P) {sh ds addr o h a ls}
    (line : Live (P.env t) s (.tcLd sh ds addr o h))
    (ha : s.val (P.env t) addr = some a)
    (he : (P.env t).tcCells sh ds.length ((a + o) % 2 ^ 32) h = some ls) :
    Prepared P (P.env t) s (.tcLd sh ds addr o h) ((a + o) % 2 ^ 32) ins M := by
  obtain ⟨hl,hw⟩ := tcCells geo he
  obtain ⟨cs,hcs,hreg,hread⟩ := elements (d := P.space) (M := M) (xs := ls) 4 (fun l => [l])
  have hg := (Option.guard_eq_some' (p := cs.length = ds.length ∧ ∀ p ∈ cs, Loaded 4 p.1 p.2)
    ()).mpr ⟨hcs.trans hl,hreg⟩
  let u : List (Access L Nat .unit) := (ls.zip cs).map fun p =>
    ⟨[p.1],.read .weak (.feed .tmem) p.2.1⟩
  have time := Single.registerClocks Prod.fst (fun p => p.2.2) (ds.zip cs) s
  refine issue (tag := .tcLd) (u := u) line rfl rfl rfl time (by simp) ?_ ?_ ?_ ?_
  · intro a w
    refine ⟨((ins,a,w),cs),?_⟩
    simp only [Instr.step,ha,tmemAt_zero_row,he,hg,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simpa using Single.grouped (xs := u) (ys := []) (by
        intro b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        rfl)
      (by simp) (Or.inl (rfl : 1 = 1))
  · apply Single.reads
    intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨Single.okRead (hread p hp) rfl rfl,rfl⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact hw _ (List.of_mem_zip hp).1

theorem storeCells (geo : Fit P) {sh addr o h xs a ls ws}
    (line : Live (P.env t) s (.tcSt sh addr o h xs))
    (ha : s.val (P.env t) addr = some a)
    (he : (P.env t).tcCells sh xs.length ((a + o) % 2 ^ 32) h = some ls)
    (hx : xs.mapM (s.val (P.env t)) = some ws) :
    Prepared P (P.env t) s (.tcSt sh addr o h xs) ((a + o) % 2 ^ 32) ins M := by
  have hw := (tcCells geo he).2
  let u : List (Access L Nat .unit) := (ls.zip ws).map fun p =>
    ⟨[p.1],.write .weak (p.2 % 2 ^ 32)⟩
  refine issue (tag := .tcSt) (u := u) (z := s) line rfl rfl rfl ⟨rfl,rfl⟩ (by simp) ?_ ?_ ?_ ?_
  · intro a w
    refine ⟨(ins,a,w),?_⟩
    simp only [Instr.step,ha,tmemAt_zero_row,he,hx,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simpa using Single.grouped (xs := []) (ys := u) (by simp)
      (by
        intro b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        rfl) (Or.inr (rfl : 2 = 2))
  · apply writeList
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨rfl,rfl⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact hw _ (List.of_mem_zip hp).1

/-! ## Matrix rows supplied by the meeting

The address check is on the actual instance. When a supplier is absent,
there is no row access and the lane faults after synchronization. Where
all rows are present, loads read them at the end of the meeting. -/

private theorem stage (geo : Fit P) {A : Type} {xs : List A}
    (f : A → Access L Empty .thread)
    (hs : Scan P.space M ((xs.map f).map (effect Empty.elim)))
    (hb : ∀ x ∈ xs, ∀ l ∈ (f x).fp, P.space l ≠ .res) :
    let ys := [xs.map fun x => Ev.acc (f x)]
    Quiet ys ∧ Scan P.space M (rows ys).flatten ∧
      PreservesBar P M ((rows ys).flatten.foldl Effect.advance M) := by
  have he : (rows [xs.map fun x => Ev.acc (f x)]).flatten =
      (xs.map f).map (effect Empty.elim) := by
    clear hs hb
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      exact congrArg (List.cons (effect Empty.elim (f x))) ih
  have hk := keeps (M := M) (es := (xs.map f).map (effect Empty.elim))
    (Q := fun l => ∃ u b, l = (P.env u).bar b) (by
      intro e hm _
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      rintro l hl ⟨i,j,rfl⟩
      exact hb x hx _ hl (geo.words.2.1 i j).1)
  dsimp only
  rw [he]
  exact ⟨by simp [Quiet],hs,fun i j _ e => by rw [hk _ ⟨i,j,rfl⟩,e]⟩

theorem loadMatrix (geo : Fit P) {tr ds addr x cs}
    (line : Live (P.env t) s (.ldmatrix tr ds addr))
    (ha : s.val (P.env t) addr = some x)
    (guarded : ds.length ∈ [1,2,4] ∧ (cs : List (Val × Nat)).length = 2 * ds.length ∧
      ∀ p ∈ cs, Loaded 2 p.1 p.2) :
    Prepared P (P.env t) s (.ldmatrix tr ds addr) x ins M := by
  apply posted false
  intro a w
  cases he : (P.env t).matrixCells tr ds.length ins with
  | none =>
    have hg := (Option.guard_eq_some' ()).mpr guarded
    apply instant
    refine reply line (fullMask rfl) ((ins,a,w),cs) (s' := none) ?_ (by simp [Quiet]) (by simp)
    simp only [Instr.step,hg,ha,he,Option.bind_eq_bind,Option.bind_some,check]
  | some ls =>
    obtain ⟨hl,hw⟩ := geo.matrixCells he
    intro N
    obtain ⟨cs',hlen,hreg,hread⟩ := elements (d := P.space) (M := N) (xs := ls) 2 id
    have hg := (Option.guard_eq_some' (p := ds.length ∈ [1,2,4] ∧ cs'.length = 2 * ds.length ∧
      ∀ p ∈ cs', Loaded 2 p.1 p.2) ()).mpr ⟨guarded.1,hlen.trans hl,hreg⟩
    let f := fun (p : List L × Val × Nat) =>
      (⟨p.1,.read .weak .ret p.2.1⟩ : Access L Empty .thread)
    have scan : Scan P.space N (((ls.zip cs').map f).map (effect Empty.elim)) := by
      apply Single.reads
      intro e he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact ⟨Single.okRead (hread p hp) rfl rfl,rfl⟩
    obtain ⟨quiet,good⟩ := stage geo f scan (fun _ hp => hw _ (List.of_mem_zip hp).1)
    let pack := fun (p : R × List (Val × Nat)) => p.2.foldr (fun c hi => cat 16 hi c.2) 0
    let z := (ds.zip (cs'.toChunks 2)).foldl (fun t p => t.set p.1 (pack p)) s
    refine ⟨_,?_,good⟩
    refine reply line (fullMask rfl) ((ins,a,w),cs') (s' := some z) ?_ quiet ?_
    · simp only [Instr.step,hg,ha,he,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · rintro _ ⟨⟩
      exact Single.registerClocks Prod.fst pack (ds.zip (cs'.toChunks 2)) s

theorem storeMatrix (geo : Fit P) {tr addr xs x vs}
    (line : Live (P.env t) s (.stmatrix tr addr xs))
    (ha : s.val (P.env t) addr = some x) (hlen : xs.length ∈ [1,2,4])
    (hx : xs.mapM (s.val (P.env t)) = some vs) :
    Prepared P (P.env t) s (.stmatrix tr addr xs) x ins M := by
  have hg := (Option.guard_eq_some' ()).mpr hlen
  apply posted false
  intro a w
  cases he : (P.env t).matrixCells tr xs.length ins with
  | none =>
    apply instant
    refine reply line (fullMask rfl) (ins,a,w) (s' := none) ?_ (by simp [Quiet]) (by simp)
    simp only [Instr.step,hg,hx,ha,he,Option.bind_eq_bind,Option.bind_some,check]
  | some ls =>
    obtain ⟨_,hw⟩ := geo.matrixCells he
    intro N
    let ws := vs.flatMap fun w => [bits w 0 16,bits w 16 16]
    let f := fun (p : List L × Nat) => (⟨p.1,.write .weak p.2⟩ : Access L Empty .thread)
    have scan : Scan P.space N (((ls.zip ws).map f).map (effect Empty.elim)) := by
      apply writeList
      intro b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact ⟨rfl,rfl⟩
    obtain ⟨quiet,good⟩ := stage geo f scan (fun _ hp => hw _ (List.of_mem_zip hp).1)
    refine ⟨_,?_,good⟩
    refine reply line (fullMask rfl) (ins,a,w) (s' := some s) ?_ quiet ?_
    · simp only [Instr.step,hg,hx,ha,he,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩

/-! ## Preparing an active meeting

Extract the offer from an existing step, before choosing a new meeting
instance. A proposed election result still satisfies the local guards.
The elected value actually received is determined by the new instance. -/

set_option maxHeartbeats 1200000 in
theorem prepare (geo : Fit P)
    {t : Th} {s z : TState R} {r : StepOut L} {g : Guard R} {i : Instr R}
    (run : ∃ rs, Run (P.env t) (P.env t).start rs s)
    (line : (P.env t).code[s.pc]? = some (g,i))
    (on_ : g.eval (P.env t) s = some true) (mask : i.mask ≠ none)
    (hv : Valid (P.env t) s r z) :
    ∃ x, legal (P.env t) s x i ∧
      ∀ ins (M : Mem L), Prepared P (P.env t) s i x ins M := by
  unfold Valid at hv
  rw [line] at hv
  obtain ⟨q,h⟩ := hv
  simp only [step,on_,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.guard_eq_some',ite_true] at h
  obtain ⟨_,hf,h⟩ := h
  have live : Live (P.env t) s i := by
    intro q r z he
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,on_,he]⟩
  cases i <;> try exact (mask rfl).elim
  case bar b n f =>
    obtain ⟨mt,u,v⟩ := q
    have hf := geo.syncs t g b n f (List.mem_of_getElem? line)
    have : ∃ id k c, s.barId (P.env t) b = some id ∧ s.val (P.env t) n = some k ∧
        (P.env t).barCount (k % 2 ^ 32) (f != .arrive) = some c := by
      rcases hf with rfl | rfl <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h <;>
        obtain ⟨id,hb,k,hn,_,hc,_⟩ := h <;> exact ⟨id,k,_,hb,hn,hc⟩
    obtain ⟨id,k,_,hb,hn,hc⟩ := this
    exact ⟨id.val,⟨k,hn,Option.isSome_iff_exists.mpr ⟨_,hc⟩⟩,fun _ _ => barrier hf live hb hn hc⟩
  case cluArrive o =>
    obtain ⟨mt,u⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_⟩ := h
    refine ⟨0,trivial,?_⟩
    intro ins M
    apply posted false
    intro a w
    apply update _ ((P.env t).round (s.clu / 2)) (.strong (.relaxed,o) .cluster) .rendezvousArrive
      (fun _ => rfl)
    intro v
    refine reply live (fullMask rfl) ((ins,a,w),v)
      (s' := some { s with clu := s.clu + 1 }) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hg,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case cluWait =>
    obtain ⟨mt,v⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_⟩ := h
    refine ⟨0,trivial,?_⟩
    intro ins M
    apply posted false
    intro a w v
    refine reply live (fullMask rfl) ((ins,a,w),v)
      (s' := some { s with clu := s.clu + 1 }) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hg,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case barWarp =>
    simp only [Instr.step] at h
    refine ⟨0,trivial,?_⟩
    intro ins M
    apply posted true
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := some s) rfl (by simp [Quiet]) ?_
    rintro _ ⟨⟩
    exact ⟨rfl,rfl⟩
  case shfl md dst p src y z m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,v,hv,u,hu,h⟩ := h
    refine ⟨x % 2 ^ 32,trivial,?_⟩
    intro ins M
    let pair := shflSrc md (P.env t).lane v u
    let next := (ins ⟨pair.1 % 32,Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set dst o.arg).set p (if pair.2 then 1 else 0)
    apply posted false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := next) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hx,hv,hu,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · intro z hz
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hz
      exact ⟨rfl,rfl⟩
  case vote md dst src neg m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,h⟩ := h
    refine ⟨if ((x != 0) != neg) then 1 else 0,trivial,?_⟩
    intro ins M
    apply posted false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := some (s.set dst (voteOf md ins)))
      ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case redux op e dst src m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,h⟩ := h
    refine ⟨x % 2 ^ 32,trivial,?_⟩
    intro ins M
    apply posted false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) (ins,a,w) (s' := some (s.set dst (reduxOf op e ins)))
      ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case elect dst p m =>
    obtain ⟨mt,x⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_,he,h⟩ := h
    refine ⟨x,trivial,?_⟩
    intro ins M
    let l := ((List.finRange 32).findSome? fun j => (ins j).map (·.arg)).getD x
    let next := { (s.set dst l).set p (if l = (P.env t).lane.val then 1 else 0)
      with elected := some l }
    apply posted false
    intro a w
    apply instant
    refine reply live (mask_of_meet h) ((ins,a,w),x) (s' := some next) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hg,he,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case alloc =>
    obtain ⟨mt,v,b,u,w,w',pv,blk⟩ := q
    exact allocate geo live (g := g) ⟨run,line,on_⟩ h
  case dealloc =>
    obtain ⟨mt,v,u,v₁,blk⟩ := q
    exact free geo live h
  case relinquish =>
    obtain ⟨mt,v,w,blk⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hl,_⟩ := h
    exact ⟨0,trivial,fun _ _ => relinquish hl live⟩
  case tcLd =>
    obtain ⟨mt,cs⟩ := q
    obtain ⟨a,ha,_,he,_⟩ := tcLdStep_cases h
    exact ⟨_,trivial,fun _ _ => loadCells geo live ha he⟩
  case tcSt =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,hx,_⟩ := h
    exact ⟨_,trivial,fun _ _ => storeCells geo live ha he hx⟩
  case tcWait b =>
    refine ⟨0,trivial,?_⟩
    intro ins M
    apply posted false
    intro a w N
    refine ⟨[[.asyncWait (if b then .tcSt else .tcLd)]],?_,trivial,fun _ _ _ h => h⟩
    refine reply live (fullMask rfl) (ins,a,w) (s' := some s) rfl (by simp [Quiet]) ?_
    rintro _ ⟨⟩
    exact ⟨rfl,rfl⟩
  case ldmatrix =>
    obtain ⟨mt,cs⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,hg,x,hx,_⟩ := h
    exact ⟨x,trivial,fun _ _ => loadMatrix geo live hx hg⟩
  case stmatrix =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,hg,_,hw,x,hx,_⟩ := h
    exact ⟨x,trivial,fun _ _ => storeMatrix geo live hx hg hw⟩
  case mmaSync =>
    obtain ⟨mt,ws⟩ := q
    exact product live h
  case setmaxnreg =>
    obtain ⟨mt,u⟩ := q
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,_⟩ := h
    refine ⟨0,trivial,?_⟩
    intro ins M
    apply posted false
    intro a w
    apply update _ l .weak
      (.wg s.pc ((P.env t).tid % 128) (P.env t).wgLanes) (fun _ => rfl)
    intro u
    refine reply live (fullMask rfl) ((ins,a,w),u) (s' := some s) ?_ (by simp [Quiet]) ?_
    · simp only [Instr.step,hl,Option.bind_eq_bind,Option.bind_some,check]
    · rintro _ ⟨⟩
      exact ⟨rfl,rfl⟩
  case cpFenceProxy => exact (geo.maps.1 t g _ _ (List.mem_of_getElem? line)).elim

end Lachesis.Exist.Lane
