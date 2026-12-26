import Kernels.MegaMoeEightGpus.BetweenPairs

/-!
# Every byte of global memory: who touches it, and that it holds a number

`global_use` says of each access of a global byte whose it is and where the byte lies; `filled` that what is read there held a number from the start on (the output is not read); `good` that each access is one of data and leaves a number if it has read one. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- An access of data, whatever it reads: no barrier's, defined and leaving a number if it reads one. -/
def Numeric {S : Launches} {C : Calls} (X : Run S C) (e : X.E) : Prop :=
  X.H.obj e = false ∧ (∀ op ∈ X.H.acc? e, (X.H.Reads e → ∃ n, X.H.rv e = .num n) → op.2.defined) ∧ (X.H.Writes e → (X.H.Reads e → ∃ n, X.H.rv e = .num n) → ∃ n, X.H.wv e = .num n)

theorem arr_of {i : Nat} (h : i < 9) : ∃ x : Arr, x.nth = i := by
  interval_cases i
  exacts [⟨.output, rfl⟩, ⟨.first, rfl⟩, ⟨.firstScale, rfl⟩, ⟨.second, rfl⟩, ⟨.secondScale, rfl⟩, ⟨.sharedFirst, rfl⟩, ⟨.sharedFirstScale, rfl⟩, ⟨.sharedSecond, rfl⟩, ⟨.sharedSecondScale, rfl⟩]

theorem sizes_at (n : Nat) (x : Arr) : (List.replicate 8 At.size ++ arrs.map (Arr.size n))[8 + x.nth]? = some (x.size n) := by
  rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_add_right _ _), List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_map]
  have : arrs[x.nth]? = some x := by cases x <;> rfl
  rw [this]; rfl

/-- A place that a launch names in an allocation lies inside it. -/
def Inside (k : Job) (l : Loc) : Prop := ∀ i b, l.2 = .heap i b → ∃ A, k.ℓ.allocs[i]? = some A ∧ b < A.size

theorem env_inside (k : Job) (t : Thread k) (plain : k.g.multi = []) : Within (env k t) (Inside k) := by
  have named {l : Front.Loc} (h : ∀ j b, l ≠ .heap j b) : Inside k (k.own l) := fun j b e => (h j b e).elim
  have W := env_within k t plain
  constructor
  · intro w al n l h
    rw [env_locate] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    intro j b e
    obtain rfl : p = .heap j b := e
    have : k.ℓ.locate k.g.d t.1 t.2 w al n = some (.heap j b) := hp
    unfold KLaunch.locate at this
    split at this
    all_goals (try dsimp only at this)
    · split at this
      · rename_i h; cases this; exact (locateIn_byte h j b rfl).elim
      · obtain ⟨_, A, h1, h2, h3, h4⟩ := allocLoc_byte this
        cases h4; exact ⟨A, h1, by omega⟩
    · split at this
      · rename_i h; cases this; exact (locateIn_byte h j b rfl).elim
      · obtain ⟨_, A, h1, h2, h3, h4⟩ := allocLoc_byte this
        cases h4; exact ⟨A, h1, by omega⟩
    · exact (locateIn_byte this j b rfl).elim
  · intro f hf; rw [(env_multi t).2 plain] at hf; cases hf
  · intro b; rw [env_bar]; exact named (by intro _ _ h; cases h)
  · intro m; rw [env_round]; exact named (by intro _ _ h; cases h)
  · intro m n; rw [env_meet]; exact named (by intro _ _ h; cases h)
  · intro l h
    rw [env_alloc] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
    cases this
    split <;> exact named (by intro _ _ h; cases h)
  · intro l h; rw [env_wg] at h; cases h; exact named (by intro _ _ h; cases h)
  all_goals
    intro p h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
  · exact named (by intro _ _ h; cases h)
  · intro l l' h
    dsimp only at h
    split at h
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      refine named fun j b e => ?_
      subst e
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
    · cases h

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {κ : Fin S.launches.length} {i j n q r : Nat} {a b e p x y : X.E} {l : Loc}

/-- What an access names has whatever its thread's surroundings give all places that they name. -/
theorem named {A : Loc → Prop} (W : ∀ t : Thread ⟨S, κ⟩, Within (env ⟨S, κ⟩ t) A) (h : X.Of κ.val e) (hm : X.H.IsMemOp e) (hl : X.H.In e l) : ∃ l0, A l0 ∧ byteOf S l0 = l := by
  obtain ⟨⟨κ', t⟩, ht, -, ⟨i, q, x, he⟩ | ⟨i, b, q, x, he, hi⟩⟩ := h.cases
  · obtain rfl : κ' = κ := Fin.ext ht
    have : ∃ a, x = .acc a := by
      cases x with
      | acc a => exact ⟨a, rfl⟩
      | _ =>
        rcases hm with hm | hm
        · simp [Reads, acc?, he] at hm
        · unfold Exec.Writes at hm; rw [he] at hm; simp [acc?, he] at hm
    obtain ⟨a, rfl⟩ := this
    obtain ⟨m, j, hm', hx⟩ := X.own_at he
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rec, hr, st, hs, hj⟩ := hx
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    have hin := (next_within (W t) h2).2 st (List.mem_of_getElem? hs) a (List.mem_of_getElem? hj)
    have : l ∈ a.fp.map (byteOf S) := by
      have : l ∈ X.H.fp e := hl
      simp only [fp, he] at this; exact this
    obtain ⟨l0, h1, h2⟩ := List.mem_map.1 this
    exact ⟨l0, hin l0 h1, h2⟩
  · obtain rfl : κ' = κ := Fin.ext ht
    obtain ⟨t', m, u, j, rec, b0, _, _, hr, hb, hi', -, hbb⟩ := X.unit_at he
    rw [hi] at hi'
    obtain ⟨rfl, -⟩ := Event.own.inj hi'
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    obtain ⟨us, h3, h4⟩ := Option.bind_eq_some_iff.1 hb
    have hin := (next_within (W t) h2).1 us (List.mem_of_getElem? h3) b0 (List.mem_of_getElem? h4)
    have hf : b.fp = b0.fp := congrArg Access.fp hbb
    have : l ∈ b.fp.map (byteOf S) := by
      have : l ∈ X.H.fp e := hl
      simp only [fp, he] at this; exact this
    obtain ⟨l0, h1, h2⟩ := List.mem_map.1 this
    exact ⟨l0, hin l0 (hf ▸ h1), h2⟩

/-- **A global byte that a kernel touches** is one of a rank's buffer, or of one of its nine tensors and inside it. -/
theorem kernel_byte (h : Setup ⟨S, κ⟩ C) (he : X.Of κ.val e) (hm : X.H.IsMemOp e) {m o : Nat} (hl : X.H.In e (none, .heap m o)) :
    m < 8 ∨ ∃ x : Arr, m = MegaMoeEightGpus.own κ.val x.nth ∧ o < x.size (⟨S, κ⟩ : Job).rows ∧ ∃ A, (⟨S, κ⟩ : Job).ℓ.allocs[8 + x.nth]? = some A ∧ A.size = x.size (⟨S, κ⟩ : Job).rows := by
  obtain ⟨⟨o0, l0⟩, ⟨h1, h2⟩, h3⟩ := named (A := fun l => Names κ.val (⟨S, κ⟩ : Job).ℓ.allocs.length l ∧ Inside ⟨S, κ⟩ l) (fun t => ⟨fun h => ⟨(env_within _ t (X.plain κ)).locate h, (env_inside _ t (X.plain κ)).locate h⟩, fun f hf => (by rw [(env_multi t).2 (X.plain κ)] at hf; exact nomatch hf), fun b => ⟨(env_within _ t (X.plain κ)).bar b, (env_inside _ t (X.plain κ)).bar b⟩, fun b => ⟨(env_within _ t (X.plain κ)).round b, (env_inside _ t (X.plain κ)).round b⟩,
    fun m n => ⟨(env_within _ t (X.plain κ)).meet m n, (env_inside _ t (X.plain κ)).meet m n⟩, fun l h => ⟨(env_within _ t (X.plain κ)).alloc l h, (env_inside _ t (X.plain κ)).alloc l h⟩, fun l h => ⟨(env_within _ t (X.plain κ)).wg l h, (env_inside _ t (X.plain κ)).wg l h⟩, fun l h => ⟨(env_within _ t (X.plain κ)).hand l h, (env_inside _ t (X.plain κ)).hand l h⟩, fun p h l l' h' => ⟨(env_within _ t (X.plain κ)).peer p h l l' h', (env_inside _ t (X.plain κ)).peer p h l l' h'⟩⟩) he hm hl
  obtain ⟨rfl, -⟩ : o0 = some κ.val ∧ _ := h1
  by_cases hp : ∃ j b, l0 = .heap j b
  · obtain ⟨j, b, rfl⟩ := hp
    rw [byteOf_heap] at h3
    obtain ⟨A, hA, hb⟩ := h2 j b rfl
    have hj : j < 17 := by
      have h4 := congrArg List.length h.host.tensors
      rw [List.length_map, List.length_append, List.length_replicate, List.length_map] at h4
      have h5 := (List.getElem?_eq_some_iff.1 hA).1
      rw [h4] at h5; exact h5
    have hmem := h.host.memories j hj
    obtain ⟨rfl, rfl⟩ : S.launches[κ].memory j = m ∧ b = o := by injection h3 with _ h3; injection h3 with a b; exact ⟨a, b⟩
    change S.launches[κ].memory j = _ at hmem
    rw [hmem]
    by_cases h8 : j < 8
    · left; rw [ite_eq_left h8]; exact h8
    · right
      obtain ⟨x, hx⟩ := arr_of (i := j - 8) (by omega)
      have h9 : 8 + x.nth = j := by omega
      have hs : A.size = x.size (⟨S, κ⟩ : Job).rows := by
        have h5 := congrArg (·[8 + x.nth]?) h.host.tensors
        rw [sizes_at, List.getElem?_map, h9, hA] at h5
        exact Option.some.inj h5
      exact ⟨x, by rw [ite_eq_right h8, hx, ← h.number], hs ▸ hb, A, by rw [h9]; exact hA, hs⟩
  · rw [byteOf_own (fun j b e => hp ⟨j, b, e⟩)] at h3
    cases h3

/-- **A writer's accesses**: its stores into the tokens, its loads of what it copies, and of its parameters. -/
theorem writer_use (hr : r < 8) (he : X.Of (writer j r) e) (hm : X.H.IsMemOp e) : Numeric X e ∧ X.H.Data e ∧ X.H.fp e ≠ [] ∧ ¬X.H.mbUpdate e ∧ (X.H.Writes e → ¬X.H.Reads e ∧ X.H.proxy e = .generic) ∧
    ∀ l, X.H.In e l → (X.H.Writes e ∧ ∃ o, l = (none, .heap r o) ∧ At.token ≤ o ∧ o < At.sharedInner) ∨ ¬X.H.Writes e ∧ ((∃ o, l = (none, .heap (source j r) o) ∧ o < At.sharedInner - At.token) ∨
      (∃ n, S.prog.init l = .num n) ∧ l.1 = some (writer j r) ∧ S.prog.space l = .param) := by
  obtain ⟨κ, hκ⟩ := he.fin
  have h := X.wsetup hκ hr
  obtain ⟨t, i, q, x, hx⟩ := writer_own hκ hr (hκ ▸ he)
  obtain ⟨rfl, hw⟩ := writer_event hκ hr t hx
  have noacc (h : ∀ a, x ≠ .acc a) : False := by
    have : X.H.acc? e = none := by cases x <;> first | exact (h _ rfl).elim | simp [acc?, hx]
    rcases hm with hm | hm
    · simp [Exec.Reads, this] at hm
    · unfold Exec.Writes at hm; rw [hx] at hm; simp [this] at hm
  have load {fp : List Loc} {n : Nat} (hx : X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) 0 (.acc ⟨fp, .read .weak .ret (.num n)⟩)) (ne : fp ≠ []) : Numeric X e ∧ X.H.Data e ∧ X.H.fp e ≠ [] ∧ ¬X.H.mbUpdate e ∧ ¬X.H.Writes e := by
    have nw : ¬X.H.Writes e := by unfold Exec.Writes; rw [hx]; simp [acc?, hx, Op.writes, Op.mapR]
    have D : X.H.Data e := .read hx
    refine ⟨⟨D.1, D.2.2, fun w => (nw w).elim⟩, D, ?_, ?_, nw⟩
    · rw [fp_own hx]; simpa [Ev.fp] using ne
    · simp [mbUpdate, upd?, acc?, hx, Op.mapR]
  have par {i' n : Nat} {v : Var} (hv : wpars[i']? = some v) (l : Loc) (hl : l ∈ (wpar ⟨S, κ⟩ v.name n).map (byteOf S)) : (∃ n, S.prog.init l = .num n) ∧ l.1 = some (writer j r) ∧ S.prog.space l = .param := by
    obtain ⟨l0, h1, rfl⟩ := List.mem_map.1 hl
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 h1
    rw [show byteOf S ((⟨S, κ⟩ : Job).own (.byte v.name none b)) = (⟨S, κ⟩ : Job).own (.byte v.name none b) from byteOf_own nofun]
    refine ⟨⟨_, h.par_init hv b⟩, congrArg some hκ, ?_⟩
    have : S.prog.space ((⟨S, κ⟩ : Job).own (.byte v.name none b)) = S.launches[κ].d.V.spaceOf (.byte v.name none b) := by
      show (((some κ.val).bind (S.launches[·]?)).elim _ _ : Space) = _
      rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
    rw [this, Vars.spaceOf, show S.launches[κ].d.V.vars = _ from h.dec.vars, ite_eq_left]
    exact List.any_eq_true.2 ⟨v, List.mem_of_getElem? hv, by rw [WSetup.par_space v (List.mem_of_getElem? hv)]; simp⟩
  have fpne : ∀ {name n}, 0 < n → wpar ⟨S, κ⟩ name n ≠ [] := fun {name n} hn e => by have := congrArg List.length e; simp [wpar] at this; omega
  have word : ∀ {i o}, word8 ⟨S, κ⟩ i o ≠ [] := fun {i o} e => by have := congrArg List.length e; simp [word8] at this
  rcases hw with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨lt, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, n, -, rfl⟩ | ⟨rfl, n, hn, rfl⟩⟩ | ⟨-, rfl⟩
  · exact (noacc fun _ e => by cases e).elim
  · obtain ⟨g, D, f, u, nw⟩ := load hx (fpne (by decide))
    exact ⟨g, D, f, u, fun w => (nw w).elim, fun l hl => .inr ⟨nw, .inr (par (i' := 2) (v := ⟨"words", .param, 3 * 2 ^ 18, 4, 4, []⟩) rfl l (by rw [Exec.In, fp_own hx] at hl; exact hl))⟩⟩
  · obtain ⟨g, D, f, u, nw⟩ := load hx (fpne (by decide))
    exact ⟨g, D, f, u, fun w => (nw w).elim, fun l hl => .inr ⟨nw, .inr (par (i' := 0) (v := ⟨"dst", .param, 2 ^ 18, 8, 8, []⟩) rfl l (by rw [Exec.In, fp_own hx] at hl; exact hl))⟩⟩
  · obtain ⟨g, D, f, u, nw⟩ := load hx (fpne (by decide))
    exact ⟨g, D, f, u, fun w => (nw w).elim, fun l hl => .inr ⟨nw, .inr (par (i' := 1) (v := ⟨"src", .param, 2 ^ 19, 8, 8, []⟩) rfl l (by rw [Exec.In, fp_own hx] at hl; exact hl))⟩⟩
  · obtain ⟨g, D, f, u, nw⟩ := load hx word
    refine ⟨g, D, f, u, fun w => (nw w).elim, fun l hl => .inr ⟨nw, .inl ?_⟩⟩
    rw [Exec.In, word_fp hκ hr t (m := source j r) h.host.memories.2 hx] at hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
    have hb := List.mem_range.1 hb
    have lt : wnum t < 19992960 := wordsN_eq ▸ lt
    exact ⟨_, rfl, by unfold At.sharedInner At.token; omega⟩
  · have s : Stores (κ := κ) X j r t e n := ⟨hx, lt, hn⟩
    have f := stores_facts hκ hr t s
    have D : X.H.Data e := .write hx
    refine ⟨⟨D.1, D.2.2, fun _ _ => ⟨n, by simp [Exec.wv, acc?, hx, Op.mapR]⟩⟩, D, fun e => absurd (f.2.2.2.2.2.2.1.symm.trans e) (by simp), by simp [mbUpdate, upd?, acc?, hx, Op.mapR], fun _ => ⟨f.2.2.1, f.2.2.2.2.1⟩, fun l hl => .inl ⟨f.2.1, ?_⟩⟩
    have hl' := hl
    rw [Exec.In, f.2.2.2.2.2.2.1] at hl'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    exact ⟨_, rfl, (writer_region hr he f.2.1 hl).2⟩
  · exact (noacc fun _ e => by cases e).elim

end Run
end Lachesis.MegaMoeEightGpus
