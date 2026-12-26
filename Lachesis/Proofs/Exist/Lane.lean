import Proofs.Exist.LaneAlloc

/-!
# Preparing a lane at a rendezvous

The CTA barrier's name is already bounded and its successful count check
fixes the target.
-/

namespace Lachesis.Exist.Lane

open Front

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
  refine reply line (fullMask rfl) (f := fun | 0 => u | _ => v) (pick := .all) (z := s) ?_ ?_ rfl
  · rcases hf with rfl | rfl <;>
      simp only [Instr.step,hb,hn,hc,Option.bind_eq_bind,Option.bind_some,Option.pure_def,check] <;> rfl
  · cases f != .arrive <;> simp [Quiet,barEvs]

set_option maxHeartbeats 500000 in
theorem product {m k a b acc sat ds as_ bs cs told pick}
    (line : Live env s (.mmaSync m k a b acc sat ds as_ bs cs))
    (h : Instr.step env s told pick (.mmaSync m k a b acc sat ds as_ bs cs) = some (r,z)) :
    ∃ x, legal env s x (.mmaSync m k a b acc sat ds as_ bs cs) ∧
      ∀ ins (M : Mem L), Prepared P env s (.mmaSync m k a b acc sat ds as_ bs cs) x ins M := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨f,hf,_,hg,xs,hxs,ys,hys,_⟩ := h
  refine ⟨ys.foldr (fun x y => bits x 0 (max 32 a.bits) + 2 ^ (max 32 a.bits) * y) 0,trivial,fun ins M => posted false fun u w =>
    answered line (fullMask rfl) (f := fun _ => u) (pick := pick) (s' := ?z) ?eq ?time⟩
  case eq =>
    simp only [Instr.step,hf,hg,hxs,hys,Option.bind_eq_bind,Option.bind_some]
    rfl
  case time =>
    intro z hz
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact (Single.registerClocks Prod.fst Prod.snd _ s).2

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
    (time : z.clu = s.clu + tick i) (tagged : ∀ n, tag ≠ .tryCancel n)
    (make : ∀ a w, ∃ f pick,
      Instr.step env s (answer ins a w f) pick i = tcIssue env s i x (answer ins a w f) pick tag u z)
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
  have e : full % 4294967296 = lineMask env s := by rw [line.1,maskAt_full mask]; rfl
  have named : (lineMask env s).testBit env.lane := by rw [line.1,maskAt_full mask]; exact full_names _
  rw [arg]
  split
  · rename_i yes
    refine ⟨false,fun a w => ?_⟩
    rw [action]
    apply instant
    obtain ⟨f,pick,hq⟩ := make a w
    simp [tcIssue,meetStep,mask,TState.val,guard,e,named,answer_ins,yes] at hq
    refine ⟨_,_,⟨line.2 _ _ hq,?_,?_,?_,stages' _,⟨[[.issue tag]],rfl,rfl⟩⟩,.inr ⟨rfl,time⟩⟩
    · simp [syncEvs,meetEv,slotAt,answer_ins]
    · simp [syncEvs,meetEv,fun n => Ne.symm (tagged n)]
    · simp [syncEvs,meetEv]
  · rename_i no
    obtain ⟨f,pick,hq⟩ := make .leftover .leftover
    simp [tcIssue,meetStep,mask,TState.val,guard,e,named,answer_ins,no,StepOut.fail] at hq
    refine ⟨_,_,⟨line.2 _ _ hq,?_,?_,?_,stages' _,⟨[[.issue tag]],rfl,rfl⟩⟩,rfl⟩
    · simp [meetEv,slotAt]
    · simp [meetEv,fun n => Ne.symm (tagged n)]
    · simp [meetEv]

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

omit [DecidableEq L] in
private theorem tcCells (geo : Basis P) {sh pk a h n ls}
    (e : (P.env t).tcCells sh pk n a h = some ls) : ∀ l ∈ ls, Cell P l := by
  unfold Env.tcCells at e
  intro l hl
  obtain ⟨i,_,hi⟩ := mapM_mem e l hl
  split at hi
  · exact (geo.locate _ _ _ _ hi).2 rfl
  · cases hi

theorem loadCells (geo : Basis P) {sh pk ds addr o h a ls}
    (line : Live (P.env t) s (.tcLd sh pk ds addr o h))
    (ha : s.val (P.env t) addr = some a)
    (he : (P.env t).tcCells sh pk ds.length ((a + o) % 2 ^ 32) h = some ls) :
    Prepared P (P.env t) s (.tcLd sh pk ds addr o h) ((a + o) % 2 ^ 32) ins M := by
  have hw := tcCells geo he
  obtain ⟨v,hv⟩ := Single.held P.space M fun j => ((ls[j]?).map ([·])).getD []
  let u : List (Access L Nat .unit) := ls.zipIdx.map fun p => ⟨[p.1],.read .weak (.feed .tmem) (v p.2)⟩
  refine issue (tag := .tcLd) (u := u) (z := ?z) line rfl rfl rfl ?time (by simp) ?make ?_ ?_ ?_
  case make =>
    intro a w
    refine ⟨v,.all,?_⟩
    simp only [Instr.step,ha,tmemAt_zero_row,he,answer_unit,Option.bind_eq_bind,Option.bind_some]
    rfl
  case time => exact (Single.registerClocks Prod.fst Prod.snd _ s).2
  · simpa using Single.grouped (xs := u) (ys := []) (by
        intro b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        rfl)
      (by simp) (Or.inl (rfl : 1 = 1))
  · apply Single.reads
    intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨l,j⟩,hp,rfl⟩ := List.mem_map.mp hb
    have read := hv j
    rw [List.mem_zipIdx_iff_getElem?.1 hp] at read
    exact ⟨Single.okRead read rfl rfl,rfl⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact hw _ (List.fst_mem_of_mem_zipIdx hp)

theorem storeCells (geo : Basis P) {sh pk addr o h xs a ls ws}
    (line : Live (P.env t) s (.tcSt sh pk addr o h xs))
    (ha : s.val (P.env t) addr = some a)
    (he : (P.env t).tcCells sh pk xs.length ((a + o) % 2 ^ 32) h = some ls)
    (hx : xs.mapM (s.val (P.env t)) = some ws) :
    Prepared P (P.env t) s (.tcSt sh pk addr o h xs) ((a + o) % 2 ^ 32) ins M := by
  have hw := tcCells geo he
  let u : List (Access L Nat .unit) := (ls.zip (ws.flatMap (tcUnpack pk))).map fun p =>
    ⟨[p.1],.write .weak p.2⟩
  refine issue (tag := .tcSt) (u := u) (z := s) line rfl rfl rfl rfl (by simp) ?_ ?_ ?_ ?_
  · intro a w
    refine ⟨fun _ => a,.all,?_⟩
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
there is no row access and the line fails after synchronization. Where
all rows are present, loads read them at the end of the meeting. -/

private theorem stage (geo : Basis P) {A : Type} {xs : List A}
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

theorem loadMatrix (geo : Basis P) {tr ds addr x}
    (line : Live (P.env t) s (.ldmatrix tr ds addr))
    (ha : s.val (P.env t) addr = some x) (hlen : ds.length ∈ [1,2,4]) :
    Prepared P (P.env t) s (.ldmatrix tr ds addr) x ins M := by
  have hg := (Option.guard_eq_some' ()).mpr hlen
  apply posted false
  intro a w
  cases he : (P.env t).matrixCells 2 tr ds.length ins with
  | none =>
    refine answered line (fullMask rfl) (f := fun _ => a) (pick := .all) (s' := none) ?_ (by simp)
    simp only [Instr.step,hg,ha,answer_ins,he,Option.bind_eq_bind,Option.bind_some,check]
  | some ls =>
    obtain ⟨_,hw⟩ := geo.matrixCells he
    intro N
    obtain ⟨v,hv⟩ := Single.held P.space N fun j => (ls[j]?).getD []
    let f := fun (p : List L × Nat) => (⟨p.1,.read .weak .ret (v p.2)⟩ : Access L Empty .thread)
    have scan : Scan P.space N ((ls.zipIdx.map f).map (effect Empty.elim)) := by
      apply Single.reads
      intro e he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      obtain ⟨⟨l,j⟩,hp,rfl⟩ := List.mem_map.mp hb
      have read := hv j
      rw [List.mem_zipIdx_iff_getElem?.1 hp] at read
      exact ⟨Single.okRead read rfl rfl,rfl⟩
    obtain ⟨quiet,good⟩ := stage geo f scan (fun _ hp => hw _ (List.fst_mem_of_mem_zipIdx hp))
    refine ⟨_,reply line (fullMask rfl) (f := v) (pick := .all) (z := ?z) ?eq quiet ?time,good⟩
    case eq =>
      simp only [Instr.step,hg,ha,answer_ins,he,answer_own,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    case time => exact (Single.registerClocks Prod.fst _ ds.zipIdx s).2

theorem storeMatrix (geo : Basis P) {k tr addr xs x vs}
    (line : Live (P.env t) s (.stmatrix k tr addr xs))
    (ha : s.val (P.env t) addr = some x) (hlen : xs.length ∈ [1,2,4])
    (hx : xs.mapM (s.val (P.env t)) = some vs) :
    Prepared P (P.env t) s (.stmatrix k tr addr xs) x ins M := by
  have hg := (Option.guard_eq_some' ()).mpr hlen
  apply posted false
  intro a w
  cases he : (P.env t).matrixCells k tr xs.length ins with
  | none =>
    refine answered line (fullMask rfl) (f := fun _ => a) (pick := .all) (s' := none) ?_ (by simp)
    simp only [Instr.step,hg,hx,ha,answer_ins,he,Option.bind_eq_bind,Option.bind_some,check]
  | some ls =>
    obtain ⟨_,hw⟩ := geo.matrixCells he
    intro N
    let ws := vs.flatMap fun w => (List.range (4 / k)).map fun h => bits w (8 * k * h) (8 * k)
    let f := fun (p : List L × Nat) => (⟨p.1,.write .weak p.2⟩ : Access L Empty .thread)
    have scan : Scan P.space N (((ls.zip ws).map f).map (effect Empty.elim)) := by
      apply writeList
      intro b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact ⟨rfl,rfl⟩
    obtain ⟨quiet,good⟩ := stage geo f scan (fun _ hp => hw _ (List.of_mem_zip hp).1)
    refine ⟨_,reply line (fullMask rfl) (f := fun _ => a) (pick := .all) (z := s) ?_ quiet rfl,good⟩
    simp only [Instr.step,hg,hx,ha,answer_ins,he,Option.bind_eq_bind,Option.bind_some,check]
    rfl

/-! ## Preparing an active meeting

Extract the offer from an existing step, before choosing a new meeting
instance. -/

set_option maxHeartbeats 1200000 in
theorem prepare (geo : Basis P)
    {t : Th} {s z : TState R} {r : StepOut L} {g : Guard R} {i : Instr R}
    (run : ∃ rs, Run (P.env t) (P.env t).start rs s)
    (line : (P.env t).code[s.pc]? = some (g,i))
    (on_ : g.eval (P.env t) s = some true) (mask : i.mask ≠ none)
    (own : ∀ a b, i ≠ .cpFenceProxy a b) (hv : Valid (P.env t) s r z) :
    ∃ x, legal (P.env t) s x i ∧
      ∀ ins (M : Mem L), Prepared P (P.env t) s i x ins M := by
  unfold Valid at hv
  rw [line] at hv
  obtain ⟨told,pick,h⟩ := hv
  simp only [step,on_,Option.bind_eq_bind,Option.bind_some,ite_true] at h
  have live : Live (P.env t) s i := by
    refine ⟨lineMask_eq line,fun told pick r z he => ?_⟩
    unfold Valid
    rw [line]
    exact ⟨told,pick,by simp [step,on_,he]⟩
  cases i <;> try exact (mask rfl).elim
  case bar b n f =>
    have hf := geo.syncs t g b n f (List.mem_of_getElem? line)
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨id,hb,k,hn,_,hc,_⟩ := h
    exact ⟨id.val,⟨k,hn,Option.isSome_iff_exists.mpr ⟨_,hc⟩⟩,fun _ _ => barrier hf live hb hn hc⟩
  case cluArrive o =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_⟩ := h
    refine ⟨0,trivial,fun ins M => posted false fun a w => ?_⟩
    apply update _ ((P.env t).round (s.clu / 2)) (.strong (.relaxed,o) .cluster) .rendezvousArrive
      (fun _ => rfl)
    intro v
    refine reply live (fullMask rfl) (f := fun _ => v) (pick := .all)
      (z := { s with clu := s.clu + 1 }) ?_ (by simp [Quiet]) rfl
    simp only [Instr.step,hg,Option.bind_eq_bind,Option.bind_some,check]
    rfl
  case cluWait =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hg,_⟩ := h
    refine ⟨0,trivial,fun ins M => posted false fun a w v => ?_⟩
    refine reply live (fullMask rfl) (f := fun _ => v) (pick := .all)
      (z := { s with clu := s.clu + 1 }) ?_ (by simp [Quiet]) rfl
    simp only [Instr.step,hg,Option.bind_eq_bind,Option.bind_some,check]
    rfl
  case barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hm,_,hf,h⟩ := h
    exact ⟨0,trivial,fun ins M => posted true fun a w =>
      instant (reply live (mask_of_meet h) (f := fun _ => a) (pick := pick) (z := s)
        (by simp only [Instr.step,hm,hf,Option.bind_eq_bind,Option.bind_some]; rfl) (by simp [Quiet]) rfl)⟩
  case elect dst p m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hm,l,hl,h⟩ := h
    exact ⟨0,trivial,fun ins M => posted false fun a w =>
      instant (reply live (mask_of_meet h) (f := fun _ => a) (pick := pick)
        (z := (s.set dst l).set p (if l = (P.env t).lane then 1 else 0)) (by simp only [Instr.step,hm,hl,Option.bind_eq_bind,Option.bind_some]; rfl) (by simp [Quiet]) rfl)⟩
  case shfl md dst p src y z m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,v,hv,u,hu,h⟩ := h
    refine ⟨x % 2 ^ 32,trivial,fun ins M => posted false fun a w =>
      answered live (mask_of_meet h) (f := fun _ => a) (pick := pick) (s' := ?z) ?eq ?time⟩
    case eq =>
      simp only [Instr.step,hx,hv,hu,answer_ins,Option.bind_eq_bind,Option.bind_some,check]
      rfl
    case time =>
      intro z hz
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hz
      rfl
  case vote md dst src neg m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,h⟩ := h
    refine ⟨if ((x != 0) != neg) then 1 else 0,trivial,fun ins M => posted false fun a w =>
      instant (reply live (mask_of_meet h) (f := fun _ => a) (pick := pick) (z := s.set dst (voteOf md ins))
        ?_ (by simp [Quiet]) rfl)⟩
    simp only [Instr.step,hx,answer_ins,Option.bind_eq_bind,Option.bind_some,check]
  case redux op e dst src m =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,h⟩ := h
    refine ⟨x % 2 ^ 32,trivial,fun ins M => posted false fun a w =>
      instant (reply live (mask_of_meet h) (f := fun _ => a) (pick := pick) (z := s.set dst (reduxOf op e ins))
        ?_ (by simp [Quiet]) rfl)⟩
    simp only [Instr.step,hx,answer_ins,Option.bind_eq_bind,Option.bind_some,check]
  case alloc => exact allocate geo live (g := g) ⟨run,line,on_⟩ h
  case dealloc => exact free geo live h
  case relinquish =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hl,_⟩ := h
    exact ⟨0,trivial,fun _ _ => relinquish hl live⟩
  case tcLd =>
    obtain ⟨a,ha,_,he,_⟩ := tcLdStep_cases h
    exact ⟨_,trivial,fun _ _ => loadCells geo live ha he⟩
  case tcSt =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,hx,_⟩ := h
    exact ⟨_,trivial,fun _ _ => storeCells geo live ha he hx⟩
  case tcWait b =>
    exact ⟨0,trivial,fun ins M => posted false fun a w N =>
      ⟨[[.asyncWait (.tc b)]],reply live (fullMask rfl) (f := fun _ => a) (pick := pick) (z := s) rfl (by simp [Quiet]) rfl,
        trivial,fun _ _ _ h => h⟩⟩
  case ldmatrix =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,hg,x,hx,_⟩ := h
    exact ⟨x,trivial,fun _ _ => loadMatrix geo live hx hg⟩
  case stmatrix =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
    obtain ⟨_,hg,_,hw,x,hx,_⟩ := h
    exact ⟨x,trivial,fun _ _ => storeMatrix geo live hx hg hw⟩
  case mmaSync => exact product live h
  case setmaxnreg =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨l,hl,_⟩ := h
    refine ⟨0,trivial,fun ins M => posted false fun a w => ?_⟩
    apply update _ l .weak
      (.wg s.pc ((P.env t).tid % 128) (P.env t).wgLanes) (fun _ => rfl)
    intro u
    refine reply live (fullMask rfl) (f := fun _ => u) (pick := .all) (z := s) ?_ (by simp [Quiet]) rfl
    simp only [Instr.step,hl,Option.bind_eq_bind,Option.bind_some,check]
    rfl
  case cpFenceProxy => exact (own _ _ rfl).elim

end Lachesis.Exist.Lane
