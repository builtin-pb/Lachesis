import Proofs.Small.MmaHandoff.DefinedReads

/-!
# The multiply hand-off: no plain write over an object's state, no strong access of a `.local` byte

For `Kernel.lean`'s kernel and every launch of it, in every admitted execution of runs stopped anywhere, of
`Exec.Invalid`'s three arms: no write that reads nothing is immediately coherence-after a write of an object's state
(`no_overwrite`, the second), and no strong access touches a `.local` byte (`no_local`, the third). `valid` joins them
with the first, every access defined on what it read (`defined_reads`, `DefinedReads.lean`). A byte's writes hold
numbers or leftover contents but `full`'s (`byte_src`); the multiply's write of a cell of D is coherence-after the
grant of it, which is caused before it (`mma_granted`, `grant_cause`), and before the free (`mma_free`).
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

omit hA in
/-- **An initial byte holds no object's state** (`KLaunch.init_byte_obj`). -/
theorem init_src {w : E} {l : Loc} {p : Option (Nat × Option Nat)} (hb : l.ByteAt p) (hwi : X.IsInit w)
    (hl : X.In w l) : (X.wv w).obj = false := by
  obtain ⟨l', v, he⟩ := hwi
  have heq : l = l' := by simpa [Exec.In, Exec.fp, he] using hl
  subst l'
  simp only [Exec.wv, he, hx.initial_value he, KLaunch.prog, KLaunch.init_byte_obj _ _ hb]

/-- **A write of a byte other than `full`'s holds no object's state**: the initial byte (`init_src`), a store of the
output (`glob_acc`), of the address or of the block (`shared_acc`). -/
theorem byte_src (hd : decodeKernelText text = .ok d) {w : E} {l : Loc} {p : Option (Nat × Option Nat)}
    (hb : l.ByteAt p) (hw : X.Writes w) (hl : X.In w l) (h8 : l ∉ full8) : (X.wv w).obj = false := by
  by_cases hwi : X.IsInit w
  · exact init_src hx hb hwi hl
  rcases loc_kind hA hx hd hl hwi with hg | ⟨nm', b', he⟩ | ⟨ln, col, he⟩ | ⟨c, hk⟩
  · rcases glob_acc hA hx hd hg (.inr hw) hwi hl with ⟨hnw, -⟩ | ⟨t, ls, n, -, he⟩
    · exact absurd hw hnw
    · simp [Exec.wv, Exec.acc?, he, Val.obj]
  · cases he
    rcases shared_acc hA hx hd (.inr hw) hwi hl with h8' | ⟨t, va, n, -, he⟩ | ⟨t, bb, -, he⟩ | ⟨t, n, -, he⟩ |
        ⟨t32, j, a, fp, op, v, -, -, he, -⟩
    · exact absurd h8' h8
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
    · simp [Exec.wv, Exec.acc?, he, Val.obj]
    · simp [Exec.wv, Exec.acc?, he, Val.obj]
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
  · subst l; simp at hb
  · rcases hk with rfl | ⟨_, _, rfl⟩ | rfl <;> simp at hb

omit hA hx in
/-- **D's cells lie in an allocation's span at its address**: the multiply's D at `a` (M = 128, N = 8: lanes 0–127,
columns 0–7 from the address) is among the 128 lanes by 32 columns spanned from the same address. -/
theorem mma_span {c t t' a a0 : Nat} {ds cs : List Loc} (ha : a % 2 ^ 32 = a0 % 2 ^ 32)
    (hds : ((launch fill out).env d c t).mmaCells (xOf a) = some ds)
    (hcs : ((launch fill out).env d c t').span a0 128 32 = some cs) : ∀ l ∈ ds, l ∈ cs := by
  intro l hl
  have hloc : ∀ n, ((launch fill out).env d c t).locate (.sp .tmem) 1 n =
      ((launch fill out).env d c t').locate (.sp .tmem) 1 n := fun n => by
    simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn]
  rw [Env.mmaCells_of_masks (xOf_masks a)] at hds
  simp only [xOf_m, xOf_n, Option.map_eq_some_iff, Mma.dAt, Nat.reduceBEq, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_fun_some] at hds
  obtain ⟨dss, hm, rfl⟩ := hds
  obtain ⟨row, hrow, hl⟩ := List.mem_flatten.1 hl
  obtain ⟨r, hr, hrr⟩ := mapM_mem hm row hrow
  obtain ⟨n, hn, hln⟩ := mapM_mem hrr l hl
  rw [List.mem_range] at hr hn
  rw [xOf_d, xOf_dRow, hloc] at hln
  have htm : tmemAt (a % 2 ^ 32) r n = tmemAt a0 r n := by
    simp only [Nat.reducePow] at ha ⊢
    unfold tmemAt
    omega
  have hmem : tmemAt a0 r n ∈ (List.range 128).flatMap fun r => (List.range 32).map (tmemAt a0 r) :=
    List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨n, List.mem_range.2 (by omega), rfl⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  have hget := (mapM_getElem? hcs).2 i
  rw [hi, Option.bind_some, ← htm, hln] at hget
  exact List.mem_of_getElem? hget.symm

omit hA hx in
/-- **Lane 0's grant and store of its address**, where its run passes its `mbarrier.init` (record 12): the grant of the
cells the allocation at `32·b` spans (record 3, stage 3) and the store of `32·b` (stage 4). -/
theorem run_grant {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs)
    (hl : 13 ≤ rs.length) :
    ∃ b cs u, env.span (32 * b) 128 32 = some cs ∧
      (3, 3, 0, Ev.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩) ∈ positions rs ∧
      (3, 4, 0, Ev.acc ⟨ta4, .write .weak (32 * b)⟩) ∈ positions rs := by
  obtain ⟨rs0, hF, hp⟩ := (upto0 hA (by norm_num)).f14 (by simpa [o0] using hl)
  unfold F14 at hF
  simp only [show (0 : Nat) < 32 by norm_num, ↓reduceIte] at hF
  obtain ⟨rs1, q, n, ⟨ii, u0, w0, b, v, u, cs, w, w', hc, rfl⟩, hq, rfl⟩ := hF
  exact ⟨b, cs, u, (hc rfl).2, (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant])).1,
    (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant])).1⟩

/-- **The multiply writes granted cells**: thread 32 passed its address load, so lane 0 granted the cells of the
allocation at `32·b` and stored `32·b` (`lead_init`, `run_grant`); thread 32's multiply is at the address it loaded,
`32·b` (`taddr_val`), and D lies in the allocation's span (`mma_span`). -/
theorem mma_granted (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out} {j x : E} {a : Nat}
    {ds : List Loc} {n : Nat} {l : Loc} (h32 : (t32.2 : Nat) = 32)
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8) []))) (hxw : X.ev x = .unit j ⟨ds, .write .weak n⟩)
    (hl : l ∈ ds) :
    ∃ (t0 : Th fill out) (g : E) (b : Nat) (cs : List Loc) (u : Val), (t0.2 : Nat) = 0 ∧
      X.ev g = .own t0 (t0, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩) ∧ l ∈ cs := by
  have hc : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
  have h16 := hx.upTo.own_lt hj
  -- lane 0's grant and store
  have hbp : bp 0 t32.2 = 3 := by simp [bp, h32]
  obtain ⟨t0, i0, h00, hi0⟩ := lead_init hA hx hd h (t := t32) (by omega)
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨b, cs, u, hcs, hgp, hg4⟩ := run_grant hs0 (by have := hx.upTo.own_lt hi0; omega)
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem hgp)
  obtain ⟨g4, hg4'⟩ := hx.own_event (ownAt_of_mem hg4)
  -- thread 32's address load and multiply record
  obtain ⟨k32, s32, hs32⟩ := hA t32
  rw [h32] at hs32
  obtain ⟨a', rs0, rd, ds', vs, ws, ⟨rs1, i1, u1, w1, u1', w1', va, hF, hva, rfl⟩, -, hp⟩ :=
    (upto1 hs32 (by norm_num)).mma rfl (by omega)
  unfold F14 at hF
  simp only [show ¬(32 : Nat) < 32 by norm_num, ↓reduceIte] at hF
  subst hF
  have h5 : (4, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions (runs t32) :=
    (positions_prefix hp (by simp [positions, posFrom, e, barRec, ld, fn, mmaR])).1
  have hr16 : (runs t32)[15]? = some (mmaR a' rd ds' vs ws) := by rw [prefix_get hp (by simp)]; simp
  obtain ⟨r5, hr5⟩ := hx.own_event (ownAt_of_mem h5)
  have e4 : bp 0 t32.2 + 1 = 4 := by simp [bp, h32]
  rw [← e4] at hr5
  obtain rfl : va = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg4' hr5
  -- the write's cells are the record's D
  obtain ⟨t', n', y', hj', hcase⟩ := unit_shape hA hx hxw
  rw [hj] at hj'
  obtain ⟨rfl, rfl⟩ : t32 = t' ∧ (15 : Nat) = n' := by cases hj'; exact ⟨rfl, rfl⟩
  rcases hcase with ⟨-, -, a'', rd', ds'', vs', ws', hok', hr16', ⟨p, -, hb⟩ | ⟨-, hb⟩⟩ | ⟨-, h17, -⟩ | ⟨-, h18, -⟩
  · simp at hb
  · simp only [Access.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hrec := congrArg StepOut.own (Option.some.inj (hr16.symm.trans hr16'))
    simp only [mmaR, List.cons.injEq, Ev.issue.injEq, and_true] at hrec
    have haa : a'' % 2 ^ 32 = (32 * b) % 2 ^ 32 := by
      simp only [Loaded, Nat.reduceMul, Nat.reducePow] at hva hrec ⊢
      simp only [AsyncOp.mma.injEq] at hrec
      omega
    obtain ⟨-, -, -, -, hds, -⟩ := hok'
    exact ⟨t0, g, b, cs, u, h00, hg,
      mma_span haa (by simpa only [hc t32] using hds) (by simpa only [hc t0] using hcs) l hl⟩
  · omega
  · omega

/-- **No write that reads nothing overwrites an object's state** (`Exec.Invalid`'s second arm): what a store of a
global byte, of the address or of the block holds no object's state there (`byte_src`); the `mbarrier.init` of `full` the initial bytes, the arrive-on
being caused after it (`init_cause`); the multiply's write of D the grant's leftover contents (`grant_rv`), the cells'
initial `.unheld` lying before the grant of them (`mma_granted`, `grant_cause`), the free lying after it (`mma_free`); no write that reads
nothing touches an object's word (`word_obj`). -/
theorem no_overwrite (hd : decodeKernelText text = .ok d) (h : X.Admitted) :
    ¬∃ w w', X.co w w' ∧ (∀ x, X.co w x → ¬X.co x w') ∧ (X.wv w).obj ∧ ¬X.Reads w' := by
  classical
  rintro ⟨w, w', hco, himm, hobj, hrw'⟩
  obtain ⟨hw, hw', l, hwl, hwl'⟩ := h.wf.co_wf w w' hco
  have hne : w ≠ w' := fun e => h.wf.co_irrefl w (e ▸ hco)
  have hi' : ¬X.IsInit w' := fun hi => h.co_cycle hco (h.wf.co_init w' w hi hw ⟨l, hwl', hwl⟩ hne.symm)
  have hinit : ∀ nm p b, l = .byte nm p b → ¬X.IsInit w := by
    rintro nm p b rfl hwi
    simp [init_src hx (l := .byte nm p b) (p := p) rfl hwi hwl] at hobj
  rcases loc_kind hA hx hd hwl' hi' with hg | ⟨nm, b, rfl⟩ | ⟨ln, col, rfl⟩ | ⟨c, hk⟩
  · have h8 : l ∉ full8 := by
      intro h
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      simp at hg
    simp [byte_src hA hx hd hg hw hwl h8] at hobj
  · by_cases h8 : Loc.byte nm (some (0, none)) b ∈ full8
    swap
    · simp [byte_src hA hx hd (l := .byte nm (some (0, none)) b) (p := some (0, none)) rfl hw hwl h8] at hobj
    · rcases full_writer hA hx hw' hi' hwl' h8 with ⟨t0, h00, he'⟩ | ⟨t32, ic, x, v, h32, hic, he'⟩
      · rcases full_writer hA hx hw (hinit _ _ _ rfl) hwl h8 with ⟨t1, h10, he⟩ | ⟨t32, ic, x, v, h32, hic, he⟩
        · obtain rfl : t1 = t0 := KLaunch.line_th_eq (h10.trans h00.symm)
          exact hne (own_unique hA (fun _ => .refl) hx he he' (hx.upTo.own_lt he) 0 fun jj z hz _ => by
            simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
            cases_type* Or And Exists <;> omega)
        · have hrw : X.Reads w := by simp [Exec.Reads, Exec.acc?, he, Access.signal, Op.reads]
          exact h.co_cycle hco (h.co_of_cause hw' hw ⟨_, hwl', hwl⟩ hne.symm
            (init_cause hA hx hd h he' h00 w hrw (fun l' => by simp [Exec.In, Exec.fp, he, he', Access.signal, Ev.fp])
              (hinit _ _ _ rfl)))
      · exact hrw' (by simp [Exec.Reads, Exec.acc?, he', Access.signal, Op.reads])
  · rcases cell_writer hA hx hw' hi' hwl' with ⟨t, b, cs, u, -, -, he'⟩ | ⟨t, a, cs, u, -, -, he'⟩ |
        ⟨t32, i, x, a, rd, ds, vs, ws, h32, hi, -, -, he'⟩
    · exact hrw' (by simp [Exec.Reads, Exec.acc?, he', Op.reads])
    · exact hrw' (by simp [Exec.Reads, Exec.acc?, he', Op.reads])
    obtain ⟨a', rfl⟩ := mma_issue hA hx hi h32
    have hl' : Loc.cell 0 ln col ∈ ds := by simpa [Exec.In, Exec.fp, he'] using hwl'
    by_cases hwi : X.IsInit w
    · obtain ⟨t0, g, b, cs, u, h00, hg, hgl⟩ := mma_granted hA hx hd h h32 hi he' hl'
      have hgw : X.Writes g := by simp [Exec.Writes, Exec.acc?, hg, Op.writes]
      have hgi : ¬X.IsInit g := fun ⟨_, _, h'⟩ => by rw [hg] at h'; cases h'
      have hgl' : X.In g (.cell 0 ln col) := by simpa [Exec.In, Exec.fp, hg, Ev.fp] using hgl
      have hwg : w ≠ g := fun e => hgi (e ▸ hwi)
      have hgx : g ≠ w' := fun e => by rw [e, he'] at hg; cases hg
      exact himm g (h.wf.co_init w g hwi hgw ⟨_, hwl, hgl'⟩ hwg)
        (h.co_of_cause hgw hw' ⟨_, hgl', hwl'⟩ hgx (grant_cause hA hx hd h hg h00 h32 hi he' hl' ⟨0, ln, col, rfl⟩))
    rcases cell_writer hA hx hw hwi hwl with ⟨t, b, cs, u, ht, hcs, he⟩ | ⟨t, a'', cs, u, ht, hcs, he⟩ |
        ⟨t, i', x', a'', rd', ds', vs', ws', -, -, -, -, he⟩
    · obtain rfl := grant_rv hA hx hd h he ht hcs
      simp [Exec.wv, Exec.acc?, he, Upd.eval, Val.obj] at hobj
    · exact h.co_cycle hco (h.co_of_cause hw' hw ⟨_, hwl', hwl⟩ hne.symm
        (mma_free hA hx hd h h32 hi he' hl' ⟨0, ln, col, rfl⟩ ht he))
    · simp [Exec.wv, Exec.acc?, he, Val.obj] at hobj
  · have hk' : (∃ c b, l = .bar c b) ∨ (∃ c w m, l = .meet c w m) ∨ ∃ c, l = .alloc c := by
      rcases hk with rfl | ⟨w, m, rfl⟩ | rfl
      exacts [.inl ⟨c, 0, rfl⟩, .inr (.inl ⟨c, w, m, rfl⟩), .inr (.inr ⟨c, rfl⟩)]
    obtain ⟨hob, -⟩ := word_obj hA hx hd (.inr hw') hi' hwl' hk'
    revert hob hrw'
    simp only [Exec.obj, Exec.Reads]
    cases X.acc? w' with
    | none => simp
    | some acc => obtain ⟨fp, op⟩ := acc; cases op <;> simp [Op.obj, Op.reads]

/-- **No access outside its definition** (`Exec.Invalid`): every access is defined on what it read (`defined_reads`),
no write that reads nothing overwrites an object's state (`no_overwrite`), and no access with a scope touches a
`.local` byte (`no_local`). -/
theorem valid (hd : decodeKernelText text = .ok d) (h : X.Admitted) : ¬X.Invalid := by
  rintro (h1 | h2 | h3)
  · exact defined_reads hA hx hd h h1
  · exact no_overwrite hA hx hd h h2
  · exact no_local hA hx hd h3

end Exec

#print axioms valid

end Lachesis.MmaHandoff
