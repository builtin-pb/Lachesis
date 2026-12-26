import Kernels.TopK.Bsp
import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Shape

/-! # An execution stopped anywhere, its barriers and what they order

`World` is an admitted execution of what the threads issued, whole or as far as a stall lets it go: thread `t` has done its first `n t` records, and of the next at most a part before a wait. Records are counted: `rnd` the block's barriers before a record, `cr` the cluster's.
-/

namespace Lachesis.TopK
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-! ## What a record is -/

section
variable (e : Env Reg Loc)

/-- What an issued record is, the `m`-th meeting if it is one, after `c` halves of the cluster's barrier. -/
inductive Desc (m c : Nat) (r : Rec) : Prop
  | quiet (h : Quiet r)
  | did {a ans} (h : Did e m c a ans r)
  | fail (h : r = failRec)
  | bad {a} (h : Bad e m a r)
end

def isMeet (r : Rec) : Bool := match r.own with | (.meet .. :: _) :: _ => true | _ => false
def isArr (r : Rec) : Bool := match r.own with | [_, _, [.acc ⟨[.cround ..], .rmw ..⟩]] => true | _ => false
def isAwait (r : Rec) : Bool := match r.own with | [_, _, [.acc ⟨[.cround ..], .read ..⟩]] => true | _ => false

/-- The meetings before record `i`, the halves of the cluster's barrier, its waits. -/
def mc (rs : List Rec) (i : Nat) : Nat := ((rs.take i).filter isMeet).length
def cc (rs : List Rec) (i : Nat) : Nat := ((rs.take i).filter fun r => isArr r || isAwait r).length
def cr (rs : List Rec) (i : Nat) : Nat := ((rs.take i).filter isAwait).length

theorem count_succ {p : Rec → Bool} {rs : List Rec} {i : Nat} {r : Rec} (h : rs[i]? = some r) :
    ((rs.take (i + 1)).filter p).length = ((rs.take i).filter p).length + if p r then 1 else 0 := by
  rw [List.take_add_one, h, Option.toList_some, List.filter_append, List.length_append]
  by_cases hp : p r <;> simp [hp]

theorem count_mono {p : Rec → Bool} {rs : List Rec} {i j : Nat} (h : i ≤ j) : ((rs.take i).filter p).length ≤ ((rs.take j).filter p).length := by
  have : rs.take i = (rs.take j).take i := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  exact ((List.take_sublist _ _).filter _).length_le

theorem count_find {p : Rec → Bool} {rs : List Rec} {i m : Nat} (h : m < ((rs.take i).filter p).length) : ∃ j < i, ∃ r, rs[j]? = some r ∧ p r = true ∧ ((rs.take j).filter p).length = m := by
  induction i with
  | zero => simp at h
  | succ i ih =>
    by_cases hm : m < ((rs.take i).filter p).length
    · obtain ⟨j, hj, h⟩ := ih hm; exact ⟨j, by omega, h⟩
    · cases hr : rs[i]? with
      | none => rw [List.take_add_one, hr] at h; simp at h; exact (hm h).elim
      | some r =>
        rw [count_succ hr] at h
        by_cases hp : p r
        · exact ⟨i, by omega, r, hr, hp, by simp [hp] at h; omega⟩
        · simp [hp] at h; omega

theorem count_lt {p : Rec → Bool} {rs : List Rec} {i j : Nat} {r : Rec} (h : rs[i]? = some r) (hp : p r = true) (hij : i < j) : ((rs.take i).filter p).length < ((rs.take j).filter p).length := by
  have := count_succ (p := p) h
  have := count_mono (p := p) (rs := rs) (Nat.succ_le_of_lt hij)
  simp [hp] at *; omega

section
variable {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec}

/-- A launch's thread: its barrier words are a block's and a cluster's. -/
structure Words (e : Env Reg Loc) : Prop where
  bar : ∃ c, e.bar 0 = .bar c 0
  round : ∀ n, ∃ i, e.round n = .cround i n

theorem Quiet.shape (h : Quiet r) : isMeet r = false ∧ isArr r = false ∧ isAwait r = false ∧ r.isBar = false := by
  obtain ⟨-, h | ⟨xs, h, hx⟩⟩ := h
  · simp [isMeet, isArr, isAwait, StepOut.isBar, h]
  · refine ⟨?_, by simp [isArr, h], by simp [isAwait, h], by simp [StepOut.isBar, h]⟩
    rw [isMeet, h]
    cases xs with
    | nil => rfl
    | cons x xs => have := hx x (.head _); cases x <;> first | rfl | exact this.elim

theorem Did.shape (hw : Words e) (h : Did e m c a ans r) : (isMeet r = true ↔ a.meets = 1) ∧ (isArr r = true ↔ ∃ s, a = .arr s) ∧ (isAwait r = true ↔ ∃ s, a = .await s) ∧ (r.isBar = true ↔ ∃ s, a = .bar s) := by
  obtain ⟨⟨b, hb⟩, hr⟩ := hw
  cases h with
  | arr => obtain ⟨i, hi⟩ := hr (c / 2); simp [isMeet, isArr, isAwait, StepOut.isBar, arrRec, meetRec, Act.meets, hi]
  | await => obtain ⟨i, hi⟩ := hr (c / 2); simp [isMeet, isArr, isAwait, StepOut.isBar, awaitRec, meetRec, Act.meets, hi]
  | bar => simp [isMeet, isArr, isAwait, StepOut.isBar, barRec, Act.meets, hb]
  | coll => simp [isMeet, isArr, isAwait, StepOut.isBar, meetRec, Act.meets]
  | @ld _ _ _ _ fps cs =>
    refine ⟨?_, by simp [isArr], by simp [isAwait], by simp [StepOut.isBar]⟩
    cases h : fps.zip cs <;> simp [isMeet, Act.meets, h]
  | @st _ _ _ vs fps =>
    refine ⟨?_, by simp [isArr], by simp [isAwait], by simp [StepOut.isBar]⟩
    cases h : fps.zip vs <;> simp [isMeet, Act.meets, h]
  | _ => simp [isMeet, isArr, isAwait, StepOut.isBar, failRec, tileRec, Act.meets]

theorem Did.count (hw : Words e) (h : Did e m c a ans r) : (if isMeet r then 1 else 0) = a.meets ∧ (if isArr r || isAwait r then 1 else 0) = a.clus := by
  obtain ⟨h1, h2, h3, -⟩ := h.shape hw
  constructor
  · cases hm : isMeet r <;> simp [hm] at h1 ⊢
    · cases a <;> simp [Act.meets] at h1 ⊢
    · exact h1.symm
  · cases a <;> simp [Act.clus] at h1 h2 h3 ⊢ <;> simp [h2, h3]

theorem Bad.shape (h : Bad e m a r) : isMeet r = true ∧ isArr r = false ∧ isAwait r = false ∧ r.isBar = false := by
  cases h <;> simp [isMeet, isArr, isAwait, StepOut.isBar, StepOut.fail, meetRec]
theorem Bad.fails (h : Bad e m a r) : r.fails = true := by cases h <;> simp

theorem failRec_shape : isMeet failRec = false ∧ isArr failRec = false ∧ isAwait failRec = false ∧ failRec.isBar = false := by
  simp [isMeet, isArr, isAwait, StepOut.isBar, failRec]

theorem count_cons {p : Rec → Bool} {rs : List Rec} {i : Nat} : ((((r :: rs).take (i + 1)).filter p).length) = (if p r then 1 else 0) + ((rs.take i).filter p).length := by
  rw [List.take_succ_cons, List.filter_cons]; by_cases h : p r <;> simp [h, Nat.add_comm]

/-- Every record of a path is described at its count of meetings and halves. -/
theorem Path.desc (hw : Words e) {n : Nat} {T T' : Tree} {m' c' : Nat} {rs : List Rec} (h : Path e n T m c rs T' m' c') : ∀ (i : Nat) r, rs[i]? = some r → Desc e (m + mc rs i) (c + cc rs i) r := by
  induction h with
  | nil => simp
  | tau _ ih => exact ih
  | quiet hq _ ih =>
    intro i r hr
    obtain ⟨h1, h2, h3, -⟩ := hq.shape
    rcases i with _ | i
    · cases hr; exact .quiet hq
    · have := ih i r hr; rw [mc, cc, count_cons, count_cons]; simpa [h1, h2, h3, mc, cc] using this
  | did hd _ ih =>
    intro i r hr
    obtain ⟨h1, h2⟩ := hd.count hw
    rcases i with _ | i
    · cases hr; exact .did hd
    · have := ih i r hr; rw [mc, cc, count_cons, count_cons, h1, h2, ← Nat.add_assoc, ← Nat.add_assoc]; exact this
  | out _ _ ih =>
    intro i r hr
    rcases i with _ | i
    · cases hr; exact .fail rfl
    · have := ih i r hr; rw [mc, cc, count_cons, count_cons]; simpa [failRec_shape.1, failRec_shape.2.1, failRec_shape.2.2.1, mc, cc] using this
  | badOn hb _ _ ih =>
    intro i r hr
    obtain ⟨h1, h2, h3, -⟩ := hb.shape
    rcases i with _ | i
    · cases hr; exact .bad hb
    · have := ih i r hr; rw [mc, cc, count_cons, count_cons]
      simpa [h1, h2, h3, mc, cc, Nat.add_assoc] using this
  | badBar hb =>
    intro i r hr
    rcases i with _ | i
    · cases hr; exact .bad hb
    · simp at hr
end

/-! ## The world -/

variable {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

theorem words (h : Setup k d) (t : Thread k) : Words (env k d t) := ⟨⟨t.1, rfl⟩, fun n => ⟨_, h.round t n⟩⟩

/-- The threads go on to their ends or to where they wait for ever. -/
def Stall (runs : Thread k → List Rec) (n : Thread k → Nat) : Prop := ∃ t, n t ≠ (runs t).length

/-- The write that is last of all at `l`. -/
def LastAt (G : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (w : E) : Prop := G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w'

/-- An admitted execution of what the threads issued, thread `t` stopped after its first `n t` records, or at a wait in the next; it has come to its end where they are fewer. -/
structure World (k : KLaunch) (d : KDecoded) (T0 : Thread k → Tree) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) : Prop where
  set : Setup k d
  later : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)
  met : (k.prog d).Met runs
  up : (k.prog d).ExecutesUpTo runs G
  adm : G.Admitted
  ini : ∀ l, ∃ e v, G.ev e = .init l v
  path : ∀ t, ∃ T' m' c', Path (env k d t) Qb (T0 t) 0 0 (runs t) T' m' c' ∧ (Stall runs n → (runs t).length ≤ n t → Rest (env k d t) m' c' T')
  event : ∀ {t i k' j x}, i < n t → ownAt runs t i k' j = some x → ∃ e, G.ev e = .own t (t, i) k' x
  lim : ∀ {e t i k' x}, G.ev e = .own t (t, i) k' x → i ≤ n t
  half : ∀ {t r}, (runs t)[n t]? = some r → r.unit = [] ∧ ∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ a.op.blocks = true
  stuck : ∀ {t r}, (runs t)[n t]? = some r → ∃ (k' j : Nat) (fp : Fp) (s : Strength Rd) (q : Cond) (v : Val), (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, .read s (.wait q) v⟩) ∧ fp ≠ [] ∧
    (∀ (k'' j' : Nat) (x : Ev Loc), k'' < k' → (r.own[k'']?).bind (·[j']?) = some x → ∃ e, G.ev e = .own t (t, n t) k'' x) ∧ ∀ z : Val, z.obj = true → (∀ w, ∀ l ∈ fp, LastAt G l w → G.wv w = z) → q.eval z ≠ some true
  joined : Warp.Covered runs G
  mode : Stall runs n → ∀ {t : Thread k} {i : Nat} {r : Rec}, i < n t → (runs t)[i]? = some r → r.fails = false
  copy : ∀ {t i ls ld lm k' v w}, i < n t → (runs t)[i]? = some (tileRec ls ld lm [] k' v w) →
    ∃ j rd cp sg, G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧ G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧
      G.ev sg = .unit j (.signal lm (.mb 0 (-k')) w) ∧ (∀ e x, G.ev e = .own t (t, i) 0 x → e = j) ∧ ∀ e b, G.ev e = .unit j b → e = rd ∨ e = cp ∨ e = sg

namespace World
variable (W : World k d T0 runs G n)
include W

theorem desc {t : Thread k} {i : Nat} {r : Rec} (hr : (runs t)[i]? = some r) : Desc (env k d t) (mc (runs t) i) (cc (runs t) i) r := by
  obtain ⟨T', m', c', hp, -⟩ := W.path t
  simpa using hp.desc (words W.set t) i r hr

/-- What a thread's event is. -/
theorem own {e : E} {t : Thread k} {q : Thread k × Nat} {k' : Nat} {x : Ev Loc} (he : G.ev e = .own t q k' x) :
    ∃ (i j : Nat) (r : Rec), q = (t, i) ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ (r.own[k']?).bind (·[j]?) = some x ∧ Desc (env k d t) (mc (runs t) i) (cc (runs t) i) r := by
  obtain ⟨i, j, r, rfl, hr, hx⟩ := W.up.own_at he
  exact ⟨i, j, r, rfl, W.lim he, hr, hx, W.desc hr⟩

/-- An event is an initial value, a thread's, or one of a copy's three. -/
theorem every (e : E) : (∃ l v, G.ev e = .init l v) ∨ (∃ t i k' x, G.ev e = .own t (t, i) k' x) ∨
    ∃ (t : Thread k) (i : Nat) (j rd cp sg : E) (dst src m mb : Nat) (ls ld lm : Fp) (v w : Val), i < n t ∧ (runs t)[i]? = some (tileRec ls ld lm [] (m % 2 ^ 32) v w) ∧
      Did (env k d t) (mc (runs t) i) (cc (runs t) i) (.copy dst src m mb) [] (tileRec ls ld lm [] (m % 2 ^ 32) v w) ∧
      G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧ G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧ G.ev sg = .unit j (.signal lm (.mb 0 (-(m % 2 ^ 32 : Nat))) w) ∧
      (e = rd ∨ e = cp ∨ e = sg) := by
  cases he : G.ev e with
  | init l v => exact .inl ⟨l, v, rfl⟩
  | own t q k' x => obtain ⟨i, _, _, rfl, -⟩ := W.own he; exact .inr (.inl ⟨t, i, k', x, rfl⟩)
  | unit j b =>
    obtain ⟨name, -, -, hn, -⟩ := id W.up
    obtain ⟨t, i, u, q, r, b0, -, hr, hb, hj, -⟩ := Prog.unit_name hn he
    have hox : (ownAt runs t i 0 u).isSome := by
      have h := hn j
      rw [hj] at h
      simp only [Prog.evAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, -⟩ := h
      simp [hx]
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 hox
    have hj' := Prog.ev_own hn hj hx'
    have hle := W.lim hj'
    have hu : r.unit ≠ [] := by rintro h; simp [h] at hb
    have hlt : i < n t := lt_of_le_of_ne hle fun h => hu (W.half (h ▸ hr)).1
    have hd := W.desc hr
    rcases hd with h | h | h | h
    · exact (hu h.1).elim
    · cases h <;> first | exact (hu rfl).elim | skip
      rename_i dst src m mb ls ld lm v w h1 h2 h3
      obtain ⟨j', rd, cp, sg, e1, e2, e3, e4, e5, e6⟩ := W.copy hlt hr
      obtain rfl := e5 j x hj'
      exact .inr (.inr ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, w, hlt, hr, .copy h1 h2 h3, e1, e2, e3, e4, e6 e b he⟩)
    · subst h; exact (hu rfl).elim
    · cases h <;> exact (hu rfl).elim

end World

/-! ## The places of an access -/

/-- The places that thread `t`'s addresses name. -/
inductive Reach (k : KLaunch) (t : Thread k) : Loc → Prop
  | sh {v o r} (h : r < 8) : Reach k t (.byte v (some (ctaOf k (rw_ k t.1) r, none)) o)
  | lc {v o} : Reach k t (.byte v (some (t.1.val, some t.2.val)) o)
  | gv {v o} : Reach k t (.byte v none o)
  | hp {i o} : Reach k t (.heap i o)
  | cl {i o} : Reach k t (.cell t.1 i o)

theorem locate_shape {V : Vars} {c u al n : Nat} {sp : Space} {l : Loc} (h : V.locate c u sp al n = some l) :
    ∃ v o, l = .byte v (match sp with | .local => some (c, some u) | .shared => some (c, none) | _ => none) o := by
  obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
  have hs : v.space = sp := by have := (List.mem_filter.1 hv).2; simpa using this
  split at h
  · cases h; exact ⟨v.name, n - v.base, by subst hs; rfl⟩
  · cases h

/-- A place of eight bits. -/
def IsB : Loc → Prop | .byte .. | .heap .. => True | _ => False

theorem located (h : Setup k d) {t : Thread k} {w : Win} {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) : Reach k t l ∧ (w ≠ .sp .tmem → IsB l) := by
  have key : ∀ {w' l}, (w' = .sp .tmem → w = .sp .tmem) → (d.vars k.dyn).locateIn k.clusters t.1 t.2 w' al n = some l → Reach k t l ∧ (w ≠ .sp .tmem → IsB l) := by
    intro w' l hw' hl
    have hs {r a : Nat} (hr : r < 8) (hl : (d.vars k.dyn).locate (k.clusters.cta t.1 r) t.2 .shared al a = some l) : Reach k t l ∧ (w ≠ .sp .tmem → IsB l) := by
      obtain ⟨v, o, rfl⟩ := locate_shape hl
      simp only [h.clusCta (h.cta t) hr]
      exact ⟨.sh hr, fun _ => trivial⟩
    have hv : PTX.vol k.clusters.shape = 8 := h.vol
    have ho {a : Nat} (hl : (d.vars k.dyn).locate t.1 t.2 .shared al a = some l) : Reach k t l ∧ (w ≠ .sp .tmem → IsB l) := by
      obtain ⟨v, o, rfl⟩ := locate_shape hl
      refine ⟨?_, fun _ => trivial⟩
      have := Reach.sh (k := k) (t := t) (v := v) (o := o) (h.rk_lt t)
      rwa [ctaOf_self] at this
    cases w' with
    | cluster =>
      simp only [Vars.locateIn, hv] at hl
      split at hl
      · exact hs ‹_› hl
      · cases hl
    | generic =>
      rw [Vars.locateIn_generic, hv] at hl
      split at hl
      · rename_i hc
        refine hs ?_ hl
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc.2)
      · split at hl
        · obtain ⟨v, o, rfl⟩ := locate_shape hl; exact ⟨.lc, fun _ => trivial⟩
        · obtain ⟨v, o, rfl⟩ := locate_shape hl; exact ⟨.gv, fun _ => trivial⟩
    | sp s =>
      cases s with
      | shared => simp only [Vars.locateIn] at hl; split at hl; · exact ho hl
                  · cases hl
      | tmem => simp only [Vars.locateIn] at hl; split at hl; · cases hl; exact ⟨.cl, fun h => (h (hw' rfl)).elim⟩
                · cases hl
      | «local» => obtain ⟨v, o, rfl⟩ := locate_shape hl; exact ⟨.lc, fun _ => trivial⟩
      | _ => obtain ⟨v, o, rfl⟩ := locate_shape hl; exact ⟨.gv, fun _ => trivial⟩
  change k.locate d t.1 t.2 w al n = _ at hl
  have heap {l} (hl : k.allocLoc al n = some l) : Reach k t l ∧ (w ≠ .sp .tmem → IsB l) := by
    unfold KLaunch.allocLoc at hl
    split at hl
    · obtain ⟨⟨A, i⟩, -, h⟩ := List.exists_of_findSome?_eq_some hl
      simp only at h; split at h
      · cases h; exact ⟨.hp, fun _ => trivial⟩
      · cases h
    · cases hl
  unfold KLaunch.locate at hl
  dsimp only at hl
  split at hl
  · split at hl
    · cases hl; exact key id ‹_›
    · exact heap hl
  · split at hl
    · cases hl; exact key id ‹_›
    · exact heap hl
  · exact key id hl

theorem bytes_low (h : Setup k d) {t : Thread k} {w : Win} {al n a : Nat} {fp : Fp} (hw : w ≠ .sp .tmem) (hb : (env k d t).bytes w al n a = some fp) : ∀ l ∈ fp, IsB l := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  intro l hl
  obtain ⟨j, -, hj⟩ := mapM_mem hb l hl
  exact (located h hj).2 hw

theorem elems_isB (h : Setup k d) {t : Thread k} {w : Win} {al n a : Nat} {fps : List Fp} (hw : w ≠ .sp .tmem) (hb : (env k d t).elems w al n a = some fps) : ∀ fp ∈ fps, ∀ l ∈ fp, IsB l := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  intro fp hf l hl
  obtain ⟨i, -, hi⟩ := mapM_mem hb fp hf
  obtain ⟨j, -, hj⟩ := mapM_mem hi l hl
  exact (located h hj).2 hw

theorem bytes_reach (h : Setup k d) {t : Thread k} {w : Win} {al n a : Nat} {fp : Fp} (hb : (env k d t).bytes w al n a = some fp) : ∀ l ∈ fp, Reach k t l := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  intro l hl
  obtain ⟨j, -, hj⟩ := mapM_mem hb l hl
  exact (located h hj).1

theorem elems_reach (h : Setup k d) {t : Thread k} {w : Win} {al n a : Nat} {fps : List Fp} (hb : (env k d t).elems w al n a = some fps) : ∀ fp ∈ fps, ∀ l ∈ fp, Reach k t l := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  intro fp hf l hl
  obtain ⟨i, -, hi⟩ := mapM_mem hb fp hf
  obtain ⟨j, -, hj⟩ := mapM_mem hi l hl
  exact (located h hj).1

/-- No access of the text is one of nvlink's or of the Tensor Memory's allocator. -/
def Plain : Op Empty .thread → Prop
  | .nc _ => False
  | .rmw _ u _ _ => (u matches .alloc .. | .dealloc .. | .relinquish _) = false
  | _ => True

/-- What access a described record has at its stage `k'`. -/
inductive AccAt (d : KDecoded) (t : Thread k) (m c : Nat) (r : Rec) : Nat → Fp → Op Empty .thread → Prop
  | data {k' fp o} (hl : ∀ l ∈ fp, Reach k t l) (hp : Plain o) (ha : r.isBar = false ∧ isArr r = false ∧ isAwait r = false) : AccAt d t m c r k' fp o
  | meetA {v} : AccAt d t m c r 0 [.meet t.1 (t.2.val / 32) full m] (.rmw .weak .rendezvousArrive none v)
  | meetW {v} : AccAt d t m c r 1 [.meet t.1 (t.2.val / 32) full m] (.read .weak (.wait (.reached 32)) v)
  | barA {site ins u0 w0 u w} (h : r = barRec (env k d t) m site ins u0 w0 u w) : AccAt d t m c r 2 [.bar t.1 0] (.rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 1024 1) none u)
  | barW {site ins u0 w0 u w} (h : r = barRec (env k d t) m site ins u0 w0 u w) : AccAt d t m c r 3 [.bar t.1 0] (.read (.strong .acquire .cta) (.wait (.past u.phase)) w)
  | arr {site mt u} (hc : c % 2 = 0) (h : r = arrRec (env k d t) m (c / 2) site mt u) : AccAt d t m c r 2 [.cround (rw_ k t.1) (c / 2)] (.rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none u)
  | await {site mt u} (hc : c % 2 = 1) (h : r = awaitRec (env k d t) m (c / 2) site mt u) : AccAt d t m c r 2 [.cround (rw_ k t.1) (c / 2)] (.read (.strong .acquire .cluster) (.wait (.reached 8192)) u)

theorem weight_one (h : Setup k d) (t : Thread k) : weight (env k d t) = 1 := by simp [weight, h.peers t]

theorem Desc.acc (h : Setup k d) {t : Thread k} {m c : Nat} {r : Rec} (hd : Desc (env k d t) m c r) {k' j : Nat} {fp : Fp} {o : Op Empty .thread} (hx : (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, o⟩)) :
    AccAt d t m c r k' fp o := by
  rcases hd with hq | hd | hf | hb
  · obtain ⟨-, h2, h3, h4⟩ := hq.shape
    obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
    · simp [h1] at hx
    · rw [h1] at hx
      rcases k' with _ | k'
      · have := hq _ (List.mem_of_getElem? (by simpa using hx))
        unfold QuietEv at this
        split at this
        · cases ‹Ev.acc _ = _›
          exact .data (fun l hl => by obtain ⟨b, rfl⟩ := this.2 l hl; exact .gv) trivial ⟨h4, h2, h3⟩
        all_goals first | (cases ‹Ev.acc _ = _›; done) | exact this.elim
      · simp at hx
  · obtain ⟨-, h2, h3, h4⟩ := hd.shape (words h t)
    have hsh (ha : ∀ s, _ ≠ Act.arr s) (hw : ∀ s, _ ≠ Act.await s) (hb : ∀ s, _ ≠ Act.bar s) : r.isBar = false ∧ isArr r = false ∧ isAwait r = false :=
      ⟨Bool.eq_false_iff.2 fun h => (h4.1 h).elim hb, Bool.eq_false_iff.2 fun h => (h2.1 h).elim ha, Bool.eq_false_iff.2 fun h => (h3.1 h).elim hw⟩
    cases hd with
    | ld he hl hc =>
      rcases k' with _ | k'
      · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨⟨l, v, n⟩, hx, hy⟩ := hx
        cases hy
        exact .data (elems_reach h he _ (List.of_mem_zip (List.mem_of_getElem? hx)).1) trivial (hsh nofun nofun nofun)
      · simp at hx
    | st he =>
      rcases k' with _ | k'
      · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨⟨l, v⟩, hx, hy⟩ := hx
        cases hy
        exact .data (elems_reach h he _ (List.of_mem_zip (List.mem_of_getElem? hx)).1) trivial (hsh nofun nofun nofun)
      · simp at hx
    | atom he _ =>
      rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .data (bytes_reach h he) rfl (hsh nofun nofun nofun)
    | coll =>
      rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, Warp.env_meet, h.peers] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · exact .meetA
      · exact .meetW
    | bar =>
      rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec, Warp.env_meet, Warp.env_bar, h.peers, h.ctaSize, weight_one h] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · exact .meetA
      · exact .meetW
      · exact .barA rfl
      · exact .barW rfl
    | arr hc =>
      rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec, Warp.env_meet, h.peers, h.round] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · exact .meetA
      · exact .meetW
      · exact .arr hc rfl
    | await hc =>
      rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec, Warp.env_meet, h.peers, h.round, h.cluSize] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · exact .meetA
      · exact .meetW
      · exact .await hc rfl
    | mbInit he _ | expect he _ =>
      rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .data (bytes_reach h he) (by first | trivial | rfl) (hsh nofun nofun nofun)
    | poll he =>
      rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hx <;> obtain ⟨rfl, rfl⟩ := hx <;>
        exact .data (bytes_reach h he) trivial (hsh nofun nofun nofun)
    | copy => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [tileRec] at hx
    | pick | mapa => simp at hx
    | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
  · subst hf; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
  · cases hb with
    | off | arg => rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hx
    | lone =>
      rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail, Warp.env_meet, h.peers] at hx <;> obtain ⟨rfl, rfl⟩ := hx
      · exact .meetA
      · exact .meetW

/-! ## The barriers' words -/

namespace World
variable (W : World k d T0 runs G n)
include W

theorem cta (t : Thread k) : G.cta t = t.1.val := by obtain ⟨_, _, _, _, _, hcta, -⟩ := id W.up; rw [hcta]; rfl
theorem cluOf {e : E} {t : Thread k} {q k' x} (he : G.ev e = .own t q k' x) : G.cluOf e = rw_ k t.1 := by
  obtain ⟨_, _, _, _, _, _, hclu, -⟩ := id W.up
  rw [Exec.cluOf, W.up.own_cta he, hclu]; exact W.set.clu (W.set.cta t)

/-- A thread's access. -/
theorem acc {e : E} {t : Thread k} {q : Thread k × Nat} {k' : Nat} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own t q k' (.acc ⟨fp, o⟩)) :
    ∃ (i : Nat) (r : Rec), q = (t, i) ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ AccAt d t (mc (runs t) i) (cc (runs t) i) r k' fp o := by
  obtain ⟨i, j, r, rfl, hi, hr, hx, hd⟩ := W.own he
  exact ⟨i, r, rfl, hi, hr, hd.acc W.set hx⟩

theorem plain {e : E} {t : Thread k} {q : Thread k × Nat} {k' : Nat} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own t q k' (.acc ⟨fp, o⟩)) :
    (∀ v, o ≠ .nc v) ∧ G.tcgen05 e = false ∧ G.allocator e = false := by
  have key : Plain o := by
    obtain ⟨i, r, rfl, -, -, h⟩ := W.acc he
    cases h <;> first | assumption | trivial | rfl
  have h2 : G.tcgen05 e = false := by
    simp only [Exec.tcgen05, he]
    cases o <;> first | rfl | exact key
  exact ⟨fun v hv => by subst hv; exact key, h2, by simp [Exec.allocator, h2]⟩

/-- Two accesses of a thread, in the order of its records. -/
theorem causalPo {a b : E} {t : Thread k} {i i' k1 k2 : Nat} {fp fp' : Fp} {x y : Op Empty .thread} (ha : G.ev a = .own t (t, i) k1 (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t (t, i') k2 (.acc ⟨fp', y⟩))
    (h : i < i' ∨ (i = i' ∧ k1 < k2)) : G.CausalPo a b :=
  W.up.access_order ha hb h (by rw [(W.plain ha).2.1, (W.plain hb).2.1]) (W.plain ha).2.2

theorem cause_po {a b : E} {t : Thread k} {i i' k1 k2 : Nat} {fp fp' : Fp} {x y : Op Empty .thread} (ha : G.ev a = .own t (t, i) k1 (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t (t, i') k2 (.acc ⟨fp', y⟩))
    (h : i < i' ∨ (i = i' ∧ k1 < k2)) : G.Cause a b := by
  obtain ⟨_, _, _, _, hro, _⟩ := id W.up
  exact cause_of_po hro ha hb h (W.plain ha).1 (W.plain hb).1

theorem generic {e : E} {t : Thread k} {q : Thread k × Nat} {k' : Nat} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own t q k' (.acc ⟨fp, o⟩)) : G.proxy e = .generic :=
  proxy_own he (by simpa using (W.plain he).1)

theorem meet_at {e : E} {t : Thread k} {i k' : Nat} {l : Loc} {o : Offer} {ins : Offers} (he : G.ev e = .own t (t, i) k' (.meet l o ins)) : l = .meet t.1 (t.2.val / 32) full (mc (runs t) i) := by
  obtain ⟨i', j, r, h0, hle, hr, hx, hd⟩ := W.own he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h0
  change l = (env k d t).meet full (mc (runs t) i)
  rcases hd with hq | hd | hf | hb
  · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
    · simp [h1] at hx
    · rw [h1] at hx; rcases k' with _ | k'
      · have : QuietEv (.meet l o ins) := hq _ (List.mem_of_getElem? (by simpa using hx))
        exact this.elim
      · simp at hx
  · cases hd with
    | ld => rcases k' with _ | k' <;> simp at hx
    | st => rcases k' with _ | k' <;> simp at hx
    | coll => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hx; exact hx.1.symm
    | bar => rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hx; exact hx.1.symm
    | arr => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec] at hx; exact hx.1.symm
    | await => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec] at hx; exact hx.1.symm
    | poll => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp at hx
    | pick | mapa => simp at hx
    | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec, tileRec] at hx
  · subst hf; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at hx
  · cases hb <;> rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hx <;> exact hx.1.symm

/-- What an event at a place is: an access, a meeting, or a copy's. -/
theorem places {e : E} {l : Loc} (hi : ¬G.IsInit e) (hl : G.In e l) :
    (∃ (t : Thread k) (i : Nat) (r : Rec) (k' : Nat) (fp : Fp) (o : Op Empty .thread), G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ AccAt d t (mc (runs t) i) (cc (runs t) i) r k' fp o ∧ l ∈ fp) ∨
    (∃ c w m, l = .meet c w full m) ∨
    ∃ (t : Thread k) (i : Nat) (j rd cp sg : E) (dst src m mb : Nat) (ls ld lm : Fp) (v w : Val), i < n t ∧ (runs t)[i]? = some (tileRec ls ld lm [] (m % 2 ^ 32) v w) ∧
      Did (env k d t) (mc (runs t) i) (cc (runs t) i) (.copy dst src m mb) [] (tileRec ls ld lm [] (m % 2 ^ 32) v w) ∧
      G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧ G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧ G.ev sg = .unit j (.signal lm (.mb 0 (-(m % 2 ^ 32 : Nat))) w) ∧
      Reach k t l ∧ (e = rd ∧ l ∈ ls ∨ e = cp ∧ l ∈ ld ∨ e = sg ∧ l ∈ lm) := by
  rcases W.every e with ⟨_, _, he⟩ | ⟨t, i, k', x, he⟩ | ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, w, hlt, hr, hd, e1, e2, e3, e4, hc⟩
  · exact (hi ⟨_, _, he⟩).elim
  · cases x with
    | acc a =>
      obtain ⟨fp, o⟩ := a
      obtain ⟨i, r, h0, hle, hr, h⟩ := W.acc he
      obtain ⟨-, rfl⟩ := Prod.mk.inj h0
      exact .inl ⟨t, _, r, k', fp, o, he, hle, hr, h, by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl⟩
    | meet l' o ins =>
      have := W.meet_at he
      exact .inr (.inl ⟨_, _, _, (show l = l' by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl).trans this⟩)
    | _ => simp [Exec.In, Exec.fp, he, Ev.fp] at hl
  · refine .inr (.inr ⟨t, i, j, rd, cp, sg, dst, src, m, mb, ls, ld, lm, v, w, hlt, hr, hd, e1, e2, e3, e4, ?_⟩)
    cases hd with
    | copy h1 h2 h3 =>
      rcases hc with rfl | rfl | rfl
      · have hl' : l ∈ ls := by simpa [Exec.In, Exec.fp, e2] using hl
        exact ⟨bytes_reach W.set h1 _ hl', .inl ⟨rfl, hl'⟩⟩
      · have hl' : l ∈ ld := by simpa [Exec.In, Exec.fp, e3] using hl
        exact ⟨bytes_reach W.set h2 _ hl', .inr (.inl ⟨rfl, hl'⟩)⟩
      · have hl' : l ∈ lm := by simpa [Exec.In, Exec.fp, e4, Access.signal] using hl
        exact ⟨bytes_reach W.set h3 _ hl', .inr (.inr ⟨rfl, hl'⟩)⟩

/-- Every access at a barrier's word. -/
theorem at_bar {e : E} {c : Nat} (hi : ¬G.IsInit e) (hl : G.In e (.bar c 0)) : ∃ (t : Thread k) (i : Nat) (r : Rec) (site : Nat) (ins : Offers) (u0 w0 u w : Val),
    t.1.val = c ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ r = barRec (env k d t) (mc (runs t) i) site ins u0 w0 u w ∧
      (G.ev e = .own t (t, i) 2 (.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 1024 1) none u⟩) ∨
        G.ev e = .own t (t, i) 3 (.acc ⟨[.bar c 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)) := by
  rcases W.places hi hl with ⟨t, i, r, k', fp, o, he, hle, hr, h, hl'⟩ | ⟨_, _, _, h⟩ | ⟨t, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h, -⟩
  · cases h with
    | data h => have := h _ hl'; cases this
    | barA h => simp at hl'; subst hl'; exact ⟨t, i, r, _, _, _, _, _, _, rfl, hle, hr, h, .inl he⟩
    | barW h => simp at hl'; subst hl'; exact ⟨t, i, r, _, _, _, _, _, _, rfl, hle, hr, h, .inr he⟩
    | _ => simp at hl'
  · cases h
  · cases h

/-- Every access at a round of a cluster's barrier. -/
theorem at_round {e : E} {c m : Nat} (hi : ¬G.IsInit e) (hl : G.In e (.cround c m)) : ∃ (t : Thread k) (i : Nat) (r : Rec) (site : Nat) (mt : Meet) (u : Val),
    rw_ k t.1 = c ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ cc (runs t) i / 2 = m ∧
      (cc (runs t) i % 2 = 0 ∧ r = arrRec (env k d t) (mc (runs t) i) m site mt u ∧ G.ev e = .own t (t, i) 2 (.acc ⟨[.cround c m], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none u⟩) ∨
        cc (runs t) i % 2 = 1 ∧ r = awaitRec (env k d t) (mc (runs t) i) m site mt u ∧ G.ev e = .own t (t, i) 2 (.acc ⟨[.cround c m], .read (.strong .acquire .cluster) (.wait (.reached 8192)) u⟩)) := by
  rcases W.places hi hl with ⟨t, i, r, k', fp, o, he, hle, hr, h, hl'⟩ | ⟨_, _, _, h⟩ | ⟨t, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h, -⟩
  · cases h with
    | data h => have := h _ hl'; cases this
    | arr hc h => simp at hl'; obtain ⟨rfl, rfl⟩ := hl'; exact ⟨t, i, r, _, _, _, rfl, hle, hr, rfl, .inl ⟨hc, h, he⟩⟩
    | await hc h => simp at hl'; obtain ⟨rfl, rfl⟩ := hl'; exact ⟨t, i, r, _, _, _, rfl, hle, hr, rfl, .inr ⟨hc, h, he⟩⟩
    | _ => simp at hl'
  · cases h
  · cases h

end World
end Lachesis.TopK
