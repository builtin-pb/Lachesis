import Proofs.Exist.Resources
import Proofs.Kit.Realizable.Products

/-!
# The resource addresses of a thread step

Ordinary thread actions get every byte from the address map. A meeting
adds single-word accesses, for its own instance and for resources such
as a CTA word. An allocator has only updates. In particular the grant's
store of an address cannot overwrite an allocator.
-/

namespace Lachesis.Exist

open Front

variable {Th Cta Clu L R : Type} [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R] {P : Prog Th Cta Clu L R}
  {t : Th} {s z : TState R} {r : StepOut L}

theorem Fit.matrixCells (geo : Fit P) {k n tr i fps}
    (e : (P.env t).matrixCells k tr n i = some fps) :
    fps.length = 4 / k * n ∧ ∀ fp ∈ fps, ∀ l ∈ fp, P.space l ≠ .res := by
  apply Realizable.matrixCells_info e
  exact fun _ _ h _ hl => ((geo.bytes h).2 _ hl).1

namespace Address

variable {x : Ev L} {slot l : L} {i : Instr R} {q : Choice i}

def Data (P : Prog Th Cta Clu L R) (x : Ev L) : Prop :=
  ∀ l ∈ x.fp, P.space l ≠ .res

private theorem bytes (fit : Fit P) {w al k n ls} {op}
    (he : (P.env t).bytes w al k n = some ls) : Data P (.acc ⟨ls,op⟩) :=
  fun _ h => ((fit.bytes he).2 _ h).1

private theorem element (fit : Fit P) {w k m n ls fp} {op}
    (he : (P.env t).elems w k m n = some ls) (hm : fp ∈ ls) : Data P (.acc ⟨fp,op⟩) := by
  obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,_,row⟩ := mapM_mem he _ hm
  intro l hl
  obtain ⟨_,_,h⟩ := mapM_mem row l hl
  exact (fit.locate _ _ _ _ h).1

set_option maxHeartbeats 1500000 in
theorem ordinary (fit : Fit P) (hi : independent i)
    (h : Instr.step (P.env t) s i q = some (r,z)) : ∀ x ∈ r.own.flatten, Data P x := by
  cases i <;> try cases hi
  all_goals try (change _ × _ at q; obtain ⟨_,_⟩ := q)
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  case ld | ldNc | st =>
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    intro x hx
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hx
    obtain ⟨_,hz,rfl⟩ := List.mem_map.mp hx
    exact element fit he (List.of_mem_zip hz).1
  case red =>
    obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
    intro x hx
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hx
    obtain ⟨_,hz,rfl⟩ := List.mem_map.mp hx
    exact element fit he (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hz)).1
  case atom | mbInit | mbInval | arrive | mbTx | test | tmapReplace =>
    obtain ⟨_,_,_,he,_⟩ := h
    cases_type* And Exists
    subst_vars
    intro x hx
    simp at hx
    subst x
    exact bytes fit he
  case cpArrive =>
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    intro x hx
    split at hx <;> simp at hx
    · rcases hx with rfl | rfl
      · simp [Data,Ev.fp]
      · exact bytes fit he
    · subst x; simp [Data,Ev.fp]
  case cpAsync | clcQuery =>
    cases_type* And Exists
    rename_i h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> simp [Data,Ev.fp]
  case trap => cases h
  all_goals cases_type* And Exists; subst_vars; simp [Data,Ev.fp]

/-- Single-word writes to resources are read-modify-writes. -/
def Update : Ev L → Prop
  | .acc ⟨_,.write ..⟩ | .acc ⟨_,.fresh ..⟩ => False
  | _ => True

def Placed (P : Prog Th Cta Clu L R) (slot : L) (x : Ev L) : Prop :=
  (∀ a, x = .acc a → a.op.reads → Uniform P a.fp) →
  ∀ l ∈ x.fp, P.space l = .res →
    (∀ u n, (P.env u).meet n = l → l = slot ∨ Budget l x) ∧ x.fp = [l] ∧ Update x

section
omit [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R]

theorem Data.placed (h : Data P x) : Placed P slot x :=
  fun _ l hl e => (h l hl e).elim

private theorem point (fp : x.fp = [l])
    (close : ∀ u n, (P.env u).meet n = l → l = slot ∨ Budget l x) (only : Update x) :
    Placed P slot x := by
  intro _ m h _
  obtain rfl : m = l := List.mem_singleton.mp (fp ▸ h)
  exact ⟨close,fp,only⟩

private theorem here (fp : x.fp = [slot]) (only : Update x) : Placed P slot x :=
  point fp (fun _ _ _ => .inl rfl) only

variable {env : Env R L}

private theorem sync {a ord m} :
    ∀ x ∈ (syncEvs env s a ord m).flatten, Placed P (env.meet s.meets) x := by
  intro x hx
  simp [syncEvs] at hx
  rcases hx with rfl|rfl|rfl <;> exact here rfl trivial

private theorem sides {ss} (h : env.sides = some ss) :
    (∃ c ∈ ss, c.tm = some) ∧
      (∀ c ∈ ss, c.tm = some ∨ ∃ p, env.pair = some p ∧ c.tm = p.peer) := by
  unfold Env.sides at h
  split at h
  · obtain rfl := Option.some.inj h
    simp [Side.own]
  · rename_i p hp
    obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> simp [hp,e]

end

private theorem alloc (fit : Fit P) (h : Allocator P l) (fp : x.fp = [l]) (only : Update x) :
    Placed P slot x := by
  apply point fp _ only
  rintro u n rfl
  exact ((fit.meeting u n).1 (.inr h)).elim

private theorem peer (fit : Fit P) {flag cond v} (hl : (P.env t).alloc = some l) :
    ∀ x ∈ ((P.env t).peerWait l flag cond v).flatten, Placed P slot x := by
  intro x hx
  cases flag <;> simp [Env.peerWait,Option.bind_eq_some_iff] at hx
  obtain ⟨_,⟨p,hp,he⟩,rfl⟩ := hx
  exact alloc fit ⟨t,l,hl,.inr ⟨p,hp,he⟩⟩ rfl trivial

private theorem grants (fit : Fit P) {ss ls vs b k}
    (hs : (P.env t).sides = some ss) (ha : (P.env t).alloc = some l)
    (hm : ss.mapM (·.tm l) = some ls)
    (hx : x ∈ ((ls.zip vs).map fun y =>
      [Ev.acc ⟨[y.1],.rmw .weak (.alloc b k) (some (.wait (.room k))) y.2⟩]).flatten) :
    Placed P slot x := by
  obtain ⟨xs,hx,h⟩ := List.mem_flatten.mp hx
  obtain ⟨⟨m,v⟩,mem,rfl⟩ := List.mem_map.mp hx
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨c,hc,e⟩ := mapM_mem hm m (List.of_mem_zip mem).1
  refine alloc fit (l := m) ?_ rfl trivial
  refine ⟨t,l,ha,?_⟩
  rcases (sides hs).2 c hc with own|⟨p,hp,peer⟩
  · rw [own] at e
    exact .inl (Option.some.inj e).symm
  · exact .inr ⟨p,hp,by rwa [← peer]⟩

end Address

omit [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R] in
/-- All cells in the same read have a common width. One local cell
suffices to establish the space of every cell in the footprint. -/
theorem Uniform.cell {fp : List L} (h : Uniform P fp) {x y : L} (hx : x ∈ fp)
    (hy : y ∈ fp) (tx : Cell P x) : Cell P y := by
  obtain ⟨_,width⟩ := h
  have eq := (width y hy).trans (width x hx).symm
  unfold Cell at *
  rw [tx] at eq
  cases he : P.space y <;> rw [he] at eq <;> cases eq

namespace Address

variable {x : Ev L} {slot l : L} {i : Instr R} {q : Choice i}

private theorem mark (fit : Fit P) {ss cs a n m b k v}
    (hs : (P.env t).sides = some ss)
    (hc : (ss.mapM fun c => do (← (P.env t).span a n m).mapM c.tm) = some cs) :
    Placed P slot (.acc ⟨cs.flatten,.rmw .weak (.alloc b k) none v⟩) := by
  intro uniform l hl res
  obtain ⟨ls,mem,inL⟩ := List.mem_flatten.mp hl
  obtain ⟨c,_,map⟩ := mapM_mem hc _ mem
  obtain ⟨ys,span,hm⟩ := Option.bind_eq_some_iff.mp map
  obtain ⟨y,hy,_⟩ := mapM_mem hm l inL
  obtain ⟨d,hd,here⟩ := (sides hs).1
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hd
  have atIdx := (mapM_getElem? hc).2 j
  simp [hj,here,span] at atIdx
  have src : y ∈ cs.flatten := List.mem_flatten.mpr ⟨ys,List.mem_of_getElem? atIdx.symm,hy⟩
  have cell : P.space l = .tmem :=
    (uniform _ rfl rfl).cell src hl (fit.cell span _ hy)
  exact Space.noConfusion (res.symm.trans cell)

private theorem hand (fit : Fit P) {p} (hp : (P.env t).pair = some p) (hf : x.fp = [p.hand]) :
    Placed P slot x := by
  apply Data.placed
  intro l hl
  obtain rfl : l = p.hand := List.mem_singleton.mp (hf ▸ hl)
  simp [(fit.pairs t p hp).1]

private theorem matrix (fit : Fit P) {k tr n m ls} {α : Type} {ys : List α}
    {f : List L × α → Op Empty .thread}
    (hl : (P.env t).matrixCells k tr n m = some ls) :
    ∀ x ∈ (ls.zip ys).map (fun p => Ev.acc ⟨p.1,f p⟩), Placed P slot x := by
  intro x hx
  obtain ⟨_,hz,rfl⟩ := List.mem_map.mp hx
  exact Data.placed ((fit.matrixCells hl).2 _ (List.of_mem_zip hz).1)

set_option maxHeartbeats 2000000 in
private theorem dependent (fit : Fit P) (hi : ¬ independent i)
    (h : Instr.step (P.env t) s i q = some (r,z)) :
    ∀ x ∈ r.own.flatten, Placed P ((P.env t).meet s.meets) x := by
  cases i <;> try exact (hi rfl).elim
  case' bar => cases ‹BarForm _›
  all_goals try (change _ × _ at q; obtain ⟨_,_⟩ := q)
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  case waitLoop | spin | casSpin =>
    obtain ⟨_,_,_,he,_⟩ := h
    cases_type* And Exists
    subst_vars
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact Data.placed (bytes fit he)
  case bar.arrive | bar.sync | bar.red =>
    cases_type* And Exists
    apply meetStep_own ‹_› sync
    intro x hx
    simp only [barEvs] at hx
    split at hx <;> simp at hx
    all_goals first
      | (rcases hx with rfl|rfl <;> exact point rfl (fun u n e => (fit.meet_bar u n _ _ e).elim) trivial)
      | (subst x; exact point rfl (fun u n e => (fit.meet_bar u n _ _ e).elim) trivial)
  case cluWait | cluArrive =>
    obtain ⟨_,_,h⟩ := h
    apply meetStep_own h sync
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun u n e => ((fit.words.1 u n).2 ⟨t,_,e.symm⟩).elim) trivial
  case barWarp | shfl | vote | redux | elect | mmaSync =>
    try cases_type* And Exists
    apply meetStep_own (by assumption) sync
    simp
  case tcWait =>
    apply meetStep_own h sync
    intro x hx
    simp at hx
    subst x
    exact Data.placed (by simp [Data,Ev.fp])
  case setmaxnreg =>
    obtain ⟨_,_,h⟩ := h
    apply meetStep_own h sync
    intro x hx
    simp at hx
    subst x
    exact point rfl (fun _ _ _ => .inr ⟨_,_,_,_,rfl⟩) trivial
  case alloc =>
    obtain ⟨_,_,_,_,l,hl,_,_,ld,hd,ss,hss,h⟩ := h
    apply tcStep_own h sync
    · intro xs h
      split at h
      · obtain rfl := Option.some.inj h
        intro x hx
        cases hp : (P.env t).pair <;> simp [hp] at hx
        all_goals
          repeat' first | (rcases hx with rfl|hx)
          all_goals first
            | exact Data.placed (bytes fit hd)
            | exact here rfl trivial
            | exact hand fit hp rfl
      · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨_,_,ls,hm,cs,hc,rfl⟩ := h
        intro x hx
        simp only [List.flatten_append,List.mem_append] at hx
        rcases hx with (((((grant|core)|rd)|put)|out)|opt)|endAt
        · exact grants fit hss hl hm grant
        · obtain rfl : x = _ := by simpa using core
          exact mark fit hss hc
        · cases hp : (P.env t).pair <;> simp [hp] at rd
          subst x
          exact hand fit hp rfl
        · cases hp : (P.env t).pair <;> simp [hp] at put
          subst x
          exact hand fit hp rfl
        · obtain rfl : x = _ := by simpa using out
          exact Data.placed (bytes fit hd)
        · split at opt <;> cases hp : (P.env t).pair <;> simp [hp] at opt
          subst x
          exact hand fit hp rfl
        · simp at endAt
          subst x
          exact here rfl trivial
    · intro x hx
      simp at hx
      subst x
      exact here rfl trivial
  case dealloc =>
    obtain ⟨_,_,_,_,_,_,l,hl,h⟩ := h
    apply tcStep_own h sync _ (peer fit hl)
    intro xs h
    obtain ⟨_,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact alloc fit ⟨t,l,hl,.inl rfl⟩ rfl trivial
    · apply Data.placed
      intro y hy
      simp [show P.space y = .tmem from fit.cell hc _ hy]
  case relinquish =>
    obtain ⟨l,hl,h⟩ := h
    apply tcStep_own h sync _ (peer fit hl)
    intro xs h
    obtain rfl := Option.some.inj h
    intro x hx
    simp at hx
    subst x
    exact alloc fit ⟨t,l,hl,.inl rfl⟩ rfl trivial
  case tcLd | tcSt =>
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact (tcIssue_events h sync (Data.placed (by simp [Data,Ev.fp]))).1
  case ldmatrix | stmatrix =>
    cases_type* And Exists
    rename_i h
    split at h
    · rename_i hls
      apply meetStep_own h sync
      rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact matrix fit hls
    · apply meetStep_own h sync; simp
  case cpFenceProxy =>
    obtain ⟨_,_,_,_,⟨r0,_⟩,hm,ls,hls,h⟩ := h
    have own : ∀ x ∈ r0.own.flatten, Placed P ((P.env t).meet s.meets) x := meetStep_own hm sync (by simp)
    split at h <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h <;>
      cases_type* And Exists <;> subst_vars <;> intro x hx <;>
      simp only [List.flatten_cons,List.flatten_nil,List.flatten_append,List.cons_append,List.nil_append,
        List.append_nil,List.mem_cons] at hx
    · rcases hx with rfl | rfl | rfl | hx
      · exact Data.placed (bytes fit hls)
      · exact Data.placed (bytes fit ‹(P.env t).bytes (.sp .global) 128 128 _ = some _›)
      · exact Data.placed (by simp [Data,Ev.fp])
      · exact own x hx
    · rcases hx with rfl | hx
      · exact Data.placed (bytes fit hls)
      · exact own x hx

end Address

variable (fit : Fit P)
include fit

theorem Fit.ordinary {g i} (line : (P.env t).code[s.pc]? = some (g,i))
    (off : g.eval (P.env t) s = some false ∨ independent i) (hv : Valid (P.env t) s r z) :
    ∀ x ∈ r.own.flatten, Address.Data P x := by
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨yes,_,h⟩|⟨_,rfl,_⟩
  · exact Address.ordinary fit (off.resolve_left (by rw [yes]; decide)) h
  · simp

theorem Fit.address (hv : Valid (P.env t) s r z) {x}
    (hx : x ∈ r.own.flatten) {l} (hl : l ∈ x.fp) (res : P.space l = .res) :
    (∀ u n, (P.env u).meet n = l → l = (P.env t).meet s.meets ∨ Budget l x) ∧
    x.fp = [l] ∧ Address.Update x := by
  have h : Address.Placed P ((P.env t).meet s.meets) x := by
    unfold Valid at hv
    split at hv
    · rename_i g i line
      rcases post_of_step hv with ⟨_,_,step⟩|⟨_,rfl,_⟩
      · by_cases ok : independent i
        · exact (Address.ordinary fit ok step x hx).placed
        · exact Address.dependent fit ok step x hx
      · cases hx
    · exact hv.elim
  refine h ?_ _ hl res
  rintro a rfl rd
  exact (fit.widths _ _ _ _ hv).1 _ hx rd

theorem Fit.update (hv : Valid (P.env t) s r z) {fp : List L} {op : Op Empty .thread}
    (hx : Ev.acc ⟨fp,op⟩ ∈ r.own.flatten) (hw : op.writes) {l} (hl : l ∈ fp)
    (res : P.space l = .res) :
    fp = [l] ∧ ∃ a u o v, op = .rmw a u o v := by
  obtain ⟨fp,upd⟩ := (fit.address hv hx hl res).2
  refine ⟨fp,?_⟩
  cases op <;> simp [Op.writes,Address.Update] at hw upd ⊢

end Lachesis.Exist
