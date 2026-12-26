import Model.Prog

/-!
# The operands of a line

What an instruction reads from the state it starts in (`Instr.srcs`), for loop detection, liveness, and the lines that a
register never written stops (`Instr.step_none_of_unread`).
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R]

/-- A line told `v` by each of its reads, at a meeting with the offers `ins`. -/
abbrev Told.all (v : Val := .num 0) (ins : Offers := fun _ => none) : Told := ⟨fun _ => v, fun _ _ => v, ins⟩

/-- A line picking `n` for each open number. -/
abbrev Pick.all (n : Nat := 0) : Pick := ⟨fun _ => n, fun _ _ _ => none⟩

/-- An operand's value as the search reads it to propose choices: 0 for a register never written, where the step
itself has no value (D82, `TState.val`). -/
def TState.num (env : Env R L) (s : TState R) (a : Src R) : Nat := (s.val env a).getD 0

/-- The register a guard reads (`Guard.eval`). -/
def Guard.srcs : Guard R → List (Src R)
  | none => []
  | some (p, _) => [.reg p]

/-- The operands a loop's body reads from before it, and those of `last`, read after it. A line supplies its
destination to later reads. -/
private def bodySrcs (last : List (Src R)) : LoopBody R → List (Src R)
  | [] => last
  | (_, d, xs) :: body => xs ++ (bodySrcs last body).filter (fun a => a.reg? != some d)

/-- The operands an instruction reads from its entry state, for loop detection, liveness and unwritten-register
faults (D82, `Instr.step_none_of_unread`). -/
def Instr.srcs : Instr R → List (Src R)
  | .ld _ _ _ _ a | .ldNc _ _ a | .ldmatrix _ _ a | .mbInval a | .cpArrive _ a | .prefetchMap a | .policy a
  | .createPolicy _ a => [a]
  | .commit a cm => a :: cm.toList
  | .tcLd _ _ _ a .. => [a]
  | .spin _ _ _ d a body _ _ => a :: (bodySrcs [] body).filter (fun a => a.reg? != some d)
  | .mma _ d _ a _ b i ms sc en => d :: a :: b :: i :: en :: ms ++ match sc with | some ((sa, _), (sb, _)) => [sa, sb] | none => []
  | .tcCp _ d _ sd => [d, sd]
  | .test _ _ a _ x t => a :: x :: t.toList
  | .waitLoop _ _ d a _ x body p _ t => a :: x :: (t.toList ++ (bodySrcs [.reg p] body).filter (fun a => a.reg? != some d))
  | .mbTx _ _ _ a x | .mbInit a x
  | .alloc a x | .dealloc a x => [a, x]
  | .cpAsync a x _ n => [a, x, n]
  | .arrive _ _ _ a n tx => [a, n, tx]
  | .st _ _ _ a xs | .tcSt _ _ a _ _ xs | .stmatrix _ _ a xs => a :: xs
  | .mmaSync _ _ _ _ _ _ _ as_ bs cs => as_ ++ bs ++ cs
  | .alu _ _ srcs | .approx _ _ _ srcs => srcs
  | .unpack _ _ a | .clcQuery _ a .. => [a]
  | .atom _ _ _ _ _ a srcs | .red _ _ _ _ _ a srcs => a :: srcs
  | .multimem _ _ a op => a :: match op with | .st _ x | .red _ _ x => [x] | .ldReduce .. => []
  | .redAsync _ _ _ a b mb => a :: b :: mb.toList
  | .stAsync _ a xs mb => a :: mb :: xs
  | .casSpin _ _ _ d a srcs body _ _ => a :: srcs ++ (bodySrcs [] body).filter (fun a => a.reg? != some d)
  | .cpBulk _ _ a b (.bytes k) mb cm _ => a :: b :: k :: mb.toList ++ cm.toList
  | .cpBulk _ _ a b (.tile bs) mb cm _ => a :: b :: bs.flatten ++ mb.toList ++ cm.toList
  | .cpBulk _ _ a b (.im2col cs os) mb cm _ => a :: b :: cs ++ os ++ mb.toList ++ cm.toList
  | .tmapReplace _ a _ v => [a, v]
  | .cpFenceProxy a b => [a, b]
  | .tmapAcquire a => [a]
  | .tryCancel a mb _ => [a, mb]
  | .cpReduce a b k _ _ => [a, b, k]
  | .shfl _ _ _ a b c m => [a, b, c, m]
  | .vote _ _ a _ m => [a, m]
  | .barWarp m | .elect _ _ m => [m]
  | .bar b n f => b :: n :: (match f with | .red _ _ c _ => [c] | _ => [])
  | .redux _ _ _ a m => [a, m]
  | .mapa _ a b => [a, b]
  | .brx idx _ => [.reg idx]
  | .bra _ | .fence _ | .cluArrive _ | .cluWait | .activemask _
  | .groupCommit _ | .launchDependents | .asyncWait _ | .relinquish | .tcWait _ | .setmaxnreg | .exit | .trap => []

private theorem exists_none_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, xs.mapM f = none → ∃ a ∈ xs, f a = none
  | [], h => by simp at h
  | x :: xs, h => by
    cases hx : f x with
    | none => exact ⟨x, by simp, hx⟩
    | some y =>
      have hxs : xs.mapM f = none := by cases hxs : xs.mapM f <;> simp_all [List.mapM_cons]
      obtain ⟨a, ha, hn⟩ := exists_none_of_mapM hxs
      exact ⟨a, by simp [ha], hn⟩

private theorem mapM_none_of_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {a : α}, a ∈ xs → f a = none → xs.mapM f = none
  | [], _, h, _ => by simp at h
  | b :: xs, a, h, ha => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.mapM_cons, ha]
    · cases hb : f b <;> simp [List.mapM_cons, hb, mapM_none_of_mem h ha]

private theorem bind_none_right {α β : Type} (x : Option α) : (x >>= fun _ => (none : Option β)) = none := by cases x <;> rfl

private theorem bind_none_right' {α β : Type} (x : Option α) : (x.bind fun _ => (none : Option β)) = none := by cases x <;> rfl

private theorem val_set_of_other (env : Env R L) (s : TState R) (d : R) (n : Nat)
    (a : Src R) (h : a.reg? ≠ some d) : (s.set d n).val env a = s.val env a := by
  cases a <;> simp_all [Src.reg?, TState.val, TState.set]

private theorem runBody_unread (env : Env R L) {last : List (Src R)} {body : LoopBody R} {s s1 : TState R} {a : Src R}
    (ha : a ∈ bodySrcs last body) (hn : s.val env a = none) (h : runBody (TState.val env) s body = some s1) :
    a ∈ last ∧ s1.val env a = none := by
  induction body generalizing s with
  | nil => simp only [runBody, Option.some.injEq] at h; exact h ▸ ⟨ha, hn⟩
  | cons line body ih =>
    obtain ⟨op, d, xs⟩ := line
    simp only [runBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨vals, hx, _, _, h⟩ := h
    rcases List.mem_append.mp ha with ha | ha
    · rw [mapM_none_of_mem ha hn] at hx; cases hx
    · obtain ⟨ha, hd⟩ := List.mem_filter.mp ha
      exact ih ha (by rwa [val_set_of_other env s d _ a (by simpa [bne_iff_ne] using hd)]) h

private theorem iter_unread (env : Env R L) {last : List (Src R)} {body : LoopBody R} {s s1 : TState R} {a : Src R}
    {d : R} {x : Nat} (ha : a ∈ (bodySrcs last body).filter fun a => a.reg? != some d) (hn : s.val env a = none)
    (h : iter env s d body x = some s1) : a ∈ last ∧ s1.val env a = none := by
  obtain ⟨ha, hd⟩ := List.mem_filter.mp ha
  exact runBody_unread env ha (by rwa [val_set_of_other env s d _ a (by simpa [bne_iff_ne] using hd)]) h

private theorem closeBody_unread (env : Env R L) {s : TState R} {a : Src R} (hn : s.val env a = none) {body : LoopBody R} :
    ∀ {ws : List R}, a ∈ bodySrcs [] body → (∀ r, a.reg? = some r → r ∉ ws) → closeBody env s ws body = none := by
  induction body with
  | nil => intro ws ha; simp [bodySrcs] at ha
  | cons line body ih =>
    obtain ⟨op, d, xs⟩ := line
    intro ws ha hw
    rcases List.mem_append.mp ha with ha | ha
    · have hf : a.reg?.filter ws.contains = none := by
        cases hr : a.reg? <;> simp_all [Option.filter]
      simp only [closeBody]
      rw [mapM_none_of_mem ha (by simp [hf, hn])]; rfl
    · obtain ⟨ha, hd⟩ := List.mem_filter.mp ha
      have := ih (ws := ws ++ [d]) ha fun r hr hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hw r hr hm
        · exact (bne_iff_ne.mp hd) (hr.trans (by simp_all))
      simp [closeBody, this, bind_none_right']

private theorem loop_unread (env : Env R L) {s : TState R} {a : Src R} {body : LoopBody R} {d p : R} {pos : Bool} (hn : s.val env a = none)
    (ha : a ∈ (bodySrcs [] body).filter fun a => a.reg? != some d) : Cond.loop env s d body p pos = none := by
  obtain ⟨ha, hd⟩ := List.mem_filter.mp ha
  simp [Cond.loop, closeBody_unread env hn (ws := [d]) ha fun r hr hm => bne_iff_ne.mp hd (hr.trans (by simpa using hm))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **An unwritten operand leaves no step.** If an operand `Instr.srcs` names holds no value, there is no step whatever
the line is told and picks, since each arm reads every operand it names (`TState.val`, D82). The check's `Cert.stuckAt` relies on this. -/
theorem Instr.step_none_of_unread (env : Env R L) (s : TState R) (told : Told) (pick : Pick) (i : Instr R)
    (h : i.srcs.mapM (s.val env) = none) : Instr.step env s told pick i = none := by
  obtain ⟨a, ha, hn⟩ := exists_none_of_mapM h
  clear h
  cases i
  case waitLoop o sc d addr ph par body p pos hint =>
    simp only [Instr.srcs, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | rfl | ha | ha
    · simp [Instr.step, hn]
    · simp [Instr.step, hn]
    · have hh : hint = some a := by simpa only [Option.mem_toList] using ha
      simp [Instr.step, hh, Option.mapM, hn]
    · cases hs : iter env s d body 1 with
      | none => simp [Instr.step, hs]
      | some s1 =>
        obtain ⟨hp, hn⟩ := iter_unread env ha hn hs
        have hs1 : Exits env p pos s1 = false := by simp [Exits, Guard.eval, List.mem_singleton.mp hp ▸ hn]
        simp [Instr.step, hs, hs1]
  case spin sem sp k d addr body p pos =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [Instr.step, hn]
    · simp [Instr.step, loop_unread env hn ha]
  case casSpin sem sp k d addr srcs body p pos =>
    simp only [Instr.srcs, List.cons_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · simp [Instr.step, hn]
    · simp [Instr.step, mapM_none_of_mem ha hn]
    · simp [Instr.step, loop_unread env hn ha]
  case tmapReplace w a' f v =>
    simp only [Instr.srcs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Instr.step, hn, bind_none_right]
  case cpFenceProxy d a' =>
    simp only [Instr.srcs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Instr.step, hn, bind_none_right]
  case tmapAcquire a' =>
    simp only [Instr.srcs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    subst ha; simp [Instr.step, hn]
  case' multimem => rename_i op; cases op
  case' mma => rename_i sc _; rcases sc with _ | ⟨⟨_, _⟩, _, _⟩
  all_goals (try (rename_i sz _ _ _; cases (sz : Span R)))
  all_goals (try (rename_i f; cases (f : BarForm R)))
  all_goals simp only [Instr.srcs, List.mem_cons, List.mem_append, List.mem_singleton, Option.mem_toList,
      List.not_mem_nil, or_false, List.cons_append, List.nil_append] at ha
  all_goals (try casesm* _ × _)
  all_goals (try casesm* Unit)
  all_goals (try casesm* _ ∨ _)
  all_goals (try subst_vars)
  all_goals (try have hm := mapM_none_of_mem ‹_ ∈ _› hn)
  all_goals (try have hm' := mapM_none_of_mem (f := fun c => (s.val env c).map (toInt 32)) ‹_ ∈ _› (by simp [hn]))
  all_goals (simp only [Instr.step])
  all_goals (try simp [-Nat.reducePow, loadStep, meetStep, tcStep, tcIssue, Instr.mask, TState.barId,
    Env.mmaOf, bind_none_right, bind_none_right', *])
  done

/-- Whether what the instruction picks can leave it without a step. -/
def Instr.picky : Instr R → Bool
  | .alu .. | .approx .. | .spin .. | .casSpin .. | .createPolicy .. | .activemask _ | .tmapReplace .. | .alloc ..
  | .multimem _ _ _ (.ldReduce ..) => true
  | _ => false

private theorem isSome_mapM {A B : Type} {f g : A → Option B} (h : ∀ a, (f a).isSome = (g a).isSome) :
    ∀ xs : List A, (xs.mapM f).isSome = (xs.mapM g).isSome
  | [] => rfl
  | x :: xs => by
    have := isSome_mapM h xs
    have hx := h x
    simp only [List.mapM_cons]
    cases hf : f x <;> cases hg : g x <;> cases hfs : xs.mapM f <;> cases hgs : xs.mapM g <;> simp_all

private theorem isSome_mapO {A B : Type} {f g : A → Option B} (h : ∀ a, (f a).isSome = (g a).isSome) {o : Option A} :
    (o.mapM f).isSome = (o.mapM g).isSome := by
  cases o with
  | none => rfl
  | some a => have := h a; cases hf : f a <;> cases hg : g a <;> simp_all [Option.mapM]

private theorem isSome_bind {A B : Type} {o : Option A} {f g : A → Option B} (h : ∀ a, (f a).isSome = (g a).isSome) :
    (o.bind f).isSome = (o.bind g).isSome := by cases o <;> [rfl; exact h _]

private theorem isSome_bind' {A B : Type} {o o' : Option A} {f g : A → Option B} (h : o.isSome = o'.isSome)
    (k : ∀ a b, (f a).isSome = (g b).isSome) : (o.bind f).isSome = (o'.bind g).isSome := by
  cases o <;> cases o' <;> first | rfl | exact k _ _ | cases h

private theorem isSome_guard {A B : Type} {o : Option A} {o' : Option B} {c : Prop} [Decidable c] (h : o.isSome = o'.isSome) :
    (guard (o.isSome ∧ c) : Option Unit).isSome = (guard (o'.isSome ∧ c) : Option Unit).isSome := by rw [h]

private theorem meetStep_free {env : Env R L} {s : TState R} {i : Instr R} {x x' : Nat} {ord ord' : Bool} {told told' : Told}
    {pick pick' : Pick}
    {rest rest' : List (List (Ev L))} {s1 s2 : Option (TState R)} {ok ok' : Bool} :
    (meetStep env s i x ord told pick rest s1 ok).isSome = (meetStep env s i x' ord' told' pick' rest' s2 ok').isSome := by
  unfold meetStep
  exact isSome_bind fun _ => isSome_bind fun _ => isSome_bind fun _ => rfl

private theorem tcStep_free {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {told told' : Told} {pick pick' : Pick}
    {rest rest' : Unit → Option (List (List (Ev L)))} (h : (rest ()).isSome = (rest' ()).isSome) {after after' : List (List (Ev L))} :
    (tcStep env s i x told pick rest after).isSome = (tcStep env s i x told' pick' rest' after').isSome := by
  simp only [tcStep]
  split
  · exact isSome_bind' h fun _ _ => meetStep_free
  · exact meetStep_free

/-- Whether an instruction that is not `picky` has a step does not hinge on what it is told or picks. -/
theorem Instr.step_free {env : Env R L} {s : TState R} {i : Instr R} (h : i.picky = false) (told told' : Told) (pick pick' : Pick) :
    (Instr.step env s told pick i).isSome = (Instr.step env s told' pick' i).isSome := by
  cases i
  case launchDependents => rfl
  case cpBulk =>
    unfold Instr.step
    refine isSome_bind fun _ => isSome_bind fun _ => isSome_bind fun _ => isSome_bind fun _ => isSome_bind fun _ =>
      isSome_bind fun _ => isSome_bind fun lm => isSome_bind fun _ => ?_
    dsimp only
    refine isSome_bind' ?_ fun _ _ => rfl
    cases lm with
    | some => simp [guard]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, or_false]
      refine isSome_guard ?_
      refine isSome_bind fun _ => isSome_bind fun _ => isSome_mapM (fun _ => ?_) _
      repeat first
        | with_reducible rfl
        | refine isSome_bind fun _ => ?_
        | refine isSome_bind' (isSome_mapO fun _ => ?_) fun _ _ => rfl
        | split
        | rfl
  case multimem op =>
    cases op
    case ldReduce => cases h
    all_goals
      unfold Instr.step
      repeat first | with_reducible rfl | refine isSome_bind fun _ => ?_ | rfl
  all_goals first
    | (cases h; done)
    | with_reducible rfl
    | (unfold Instr.step
       repeat first
         | with_reducible rfl
         | exact meetStep_free
         | (simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact meetStep_free)
         | refine tcStep_free ?_
         | refine isSome_bind fun _ => ?_
         | refine isSome_bind' (isSome_mapM (fun _ => ?_) _) fun _ _ => ?_
         | (refine isSome_bind' ?_ fun _ _ => ?_; exact meetStep_free)
         | split
         | rfl)

private theorem length_of_mapM {A B : Type} {f : A → Option B} : ∀ {xs : List A} {ys : List B}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; simp [h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, zs, hz, rfl⟩ := h
    simp [length_of_mapM hz]

set_option maxHeartbeats 2000000 in
/-- Whether some pick gives an instruction a step does not hinge on what it is told, but for an allocation, whose base
fits what it read, and a `multimem.ld_reduce`, whose result reduces it. -/
theorem Instr.step_told {env : Env R L} {s : TState R} {i : Instr R} (na : ¬i matches .alloc .. | .multimem ..) {told : Told} {pick : Pick} {r : StepOut L} {s' : TState R}
    (h : Instr.step env s told pick i = some (r, s')) (told' : Told) : ∃ pick' r' s'', Instr.step env s told' pick' i = some (r', s'') := by
  have key : (∃ pick', (Instr.step env s told' pick' i).isSome) → ∃ pick' r' s'', Instr.step env s told' pick' i = some (r', s'') :=
    fun ⟨p, hp⟩ => let ⟨⟨r', s''⟩, h⟩ := Option.isSome_iff_exists.1 hp; ⟨p, r', s'', h⟩
  apply key
  by_cases hp : i.picky = false
  · exact ⟨pick, by rw [Instr.step_free hp told' told pick pick, h]; rfl⟩
  cases i <;> first | exact absurd rfl hp | exact absurd rfl na | skip
  case tmapReplace w a f v =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, ha, l, hl, x, hv, -⟩ := h
    have len : l.length = 128 := by
      simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
      obtain ⟨_, -, hl⟩ := hl
      simpa using length_of_mapM hl
    have bits (new : Option Tmap) : ∃ y < 2 ^ 1024, ∀ m ∈ new, env.mapOf y = some m ∨ ¬env.Reads m := by
      cases new with
      | none => exact ⟨0, by positivity, by simp⟩
      | some m =>
        by_cases hr : env.Reads m
        · obtain ⟨y, hy, hm⟩ := hr
          exact ⟨y, hy, fun n hn => .inl (by cases hn; exact hm)⟩
        · exact ⟨0, by positivity, fun n hn => .inr (by cases hn; exact hr)⟩
    obtain ⟨y, hy, hm⟩ := bits (match told'.own 0 with | .num n => (env.mapOf n).bind (·.set f x) | _ => none)
    refine ⟨{ pick with num := fun _ => y }, ?_⟩
    simp only [Instr.step, ha, hl, hv, Option.bind_eq_bind, Option.bind_some, len]
    rw [guard, if_pos ⟨by simpa using hy, hm⟩]
    rfl
  all_goals
    refine ⟨pick, Eq.trans ?_ (Option.isSome_iff_exists.2 ⟨_, h⟩)⟩
    unfold Instr.step
    repeat first
      | with_reducible rfl
      | exact meetStep_free
      | refine tcStep_free ?_
      | refine isSome_bind fun _ => ?_
      | refine isSome_bind' (isSome_mapM (fun _ => ?_) _) fun _ _ => ?_
      | split
      | rfl

end Lachesis
