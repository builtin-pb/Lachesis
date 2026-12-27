import Kernels.GatedDelta.TruthOutput
import Proofs.Kit.Warp.Sites

/-! # Which lines can write global memory

All but the global stores, the edits of maps and the copies to global memory write only shared bytes, cells and the
words of synchronization. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

def near : Win → Bool
  | .sp .shared | .sp .tmem | .cluster => true
  | _ => false

/-- An environment that names no global byte. -/
def blind (e : Env Nat Loc) : Env Nat Loc := { e with locate := fun w al n => bif near w then e.locate w al n else none }

def tame : Instr Nat → Bool
  | .st _ w _ _ _ | .arrive _ w _ _ _ _ | .cpBulk w _ _ _ _ _ _ _ => near w
  | .tmapReplace .. => false
  | _ => true

/-- The record writes no global byte. -/
def Off (d : KDecoded) (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .global) ∧
    ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .global

def direct : Instr Nat → Bool
  | .ld .. | .cpAsync .. | .cpBulk .. | .mma .. | .commit .. | .prefetchMap .. | .tmapAcquire .. => false
  | _ => true

theorem blind_step {e : Env Nat Loc} {s : State} {u : Told} {v : Pick} {i : Instr Nat} (hf : fits i = true) (ht : tame i = true)
    (hn : direct i = true) : Instr.step (blind e) s u v i = Instr.step e s u v i := by
  cases i <;> simp only [fits, tame, direct, Bool.false_eq_true] at hf ht hn
  case st w _ _ _ => rcases w with _ | w | _ <;> first | rfl | (cases w <;> first | rfl | cases ht) | cases ht
  case arrive w _ _ _ _ => rcases w with _ | w | _ <;> first | rfl | (cases w <;> first | rfl | cases ht) | cases ht
  all_goals rfl

theorem locate_near {t : Thread k} {w : Win} {al n : Nat} {l : Loc} (hw : near w = true) (h : (env k d t).locate w al n = some l) : d.V.spaceOf l ≠ .global := by
  have h : k.locate d t.1 t.2 w al n = some l := h
  have sh : ∀ {c a}, (d.vars k.dyn).locate c t.2 .shared al a = some l → d.V.spaceOf l ≠ .global := by
    intro c a h
    unfold Vars.locate at h
    obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some h
    have hs : v.space = .shared := by simpa using (List.mem_filter.1 hv).2
    split at hf
    · cases hf; rw [hs]; simp [Vars.spaceOf]
    · cases hf
  rcases w with _ | w | _
  · cases hw
  · cases w <;> first | cases hw | skip
    · simp only [KLaunch.locate, Vars.locateIn] at h
      split at h
      · exact sh h
      · cases h
    · simp only [KLaunch.locate, Vars.locateIn] at h
      split at h
      · cases h; simp [Vars.spaceOf]
      · cases h
  · simp only [KLaunch.locate, Vars.locateIn] at h
    split at h
    · exact sh h
    · cases h

theorem bytes_near {t : Thread k} {w : Win} {al m n : Nat} {ls : List Loc} (hw : near w = true) (h : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, d.V.spaceOf l ≠ .global := by
  intro l hl
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, h⟩ := mapM_mem h l hl
  exact locate_near hw h

theorem Off.nil : Off d ⟨[], []⟩ := ⟨by simp, by simp⟩

theorem tame_off (h : Setup k d) {t : Thread k} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} (hf : fits i = true) (ht : tame i = true)
    (hs : Instr.step (env k d t) s u v i = some (r, z)) : Off d r := by
  have np : d.paired = false := by rw [h.program]; rfl
  have hpr := env_pair np t
  by_cases hn : direct i = true
  · rw [← blind_step hf ht hn] at hs
    obtain ⟨hu, pre, sync, post, he, hsy, hpre, hpost⟩ := instr_fp (env := blind (env k d t)) (by exact hpr) hs (by rfl)
    have place : ∀ {l}, Placed (blind (env k d t)) i true l → d.V.spaceOf l ≠ .global := by
      rintro l (⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl)
      · simp only [blind] at hl
        cases hw : near w <;> rw [hw] at hl
        · cases hl
        · exact locate_near hw hl
      · exact fun h => by cases h
      · exact fun h => by cases h
      · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc (t := t.2.val) hl; exact fun h => by cases h
      · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm; exact fun h => by cases h
    have hb : ∀ {sy la : Bool} {b : Access Loc Empty .thread}, Beside (Placed (blind (env k d t)) i) (blind (env k d t)) s (i.maskAt (blind (env k d t)) s) sy la (.acc b) →
        b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .global := by
      rintro sy la b (hb | ⟨-, -, hfp, -⟩) hw l hl
      · exact place (by simpa [hw] using hb l hl)
      · rw [hfp, List.mem_singleton] at hl; subst hl; exact fun h => by cases h
    refine ⟨fun st hst b hbs hw l hl => ?_, fun us hus b hb hw l hl => place (by simpa [hw] using hu us hus b hb l hl)⟩
    rw [he, List.mem_append, List.mem_append] at hst
    rcases hst with (hst | hst) | hst
    · exact hb (hpre st hst _ hbs) hw l hl
    · rcases hsy with rfl | ⟨x, ord, told, rfl⟩
      · simp at hst
      · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> subst hl <;> exact fun h => by cases h
    · exact hb (hpost st hst _ hbs) hw l hl
  · cases i <;> simp only [direct, reduceCtorEq, not_true_eq_false, not_false_eq_true] at hn
    case ld =>
      simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, -, _, -, rfl, -⟩ := hs
      refine ⟨fun st hst b hb hw => ?_, by simp⟩
      simp only [List.mem_singleton] at hst; subst hst
      obtain ⟨_, -, hb⟩ := List.mem_map.1 hb
      cases hb; cases hw
    case cpAsync =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
      obtain ⟨_, -, _, -, _, -, ld, hld, _, -, hs⟩ := hs
      have hd := bytes_near rfl hld
      split at hs
      all_goals
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, exists_eq_left'] at hs
        first | obtain ⟨rfl, -⟩ := hs | obtain ⟨ls, hls, rfl, -⟩ := hs
        refine ⟨by simp, fun us hus b hb hw l hl => ?_⟩
        simp only [List.mem_singleton] at hus; subst hus
        rcases List.mem_append.1 hb with hb | hb
        · first
          | (simp at hb; done)
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
             rcases hb with rfl | rfl
             · cases hw
             · exact hd l (List.mem_of_mem_take hl))
        · split at hb
          · simp at hb; subst hb; exact hd l (List.mem_of_mem_drop hl)
          · simp at hb
    case cpBulk dw sw dst src sz mb cm g =>
      refine ⟨fun st hst b hb => ?_, fun u hu b hb hw l hl => ?_⟩
      · obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own hs
        rw [own] at hst
        rcases List.mem_cons.1 hst with rfl | hst
        · obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
        · rw [hf st hst, List.mem_singleton] at hb; cases hb
      · have hdw {w ad cm'} (hw : (w, ad) ∈ (env k d t).dests dw cm') : near w = true := by
          rcases dests_win _ hw with h' | h'
          · simp only at h'; subst h'; exact ht
          · simp only at h'; subst h'; rfl
        obtain ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, -, hw', ⟨_, _, _, _, -, rfl, hm⟩ | ⟨hd, -⟩⟩ := bulk_access hs hu hb
        · cases hw
        · cases hw
        · exact bytes_near (hdw hw') hm l hl
        · obtain ⟨_, _, -, hn⟩ := hd l hl
          exact locate_near (hdw hw') hn
    case mma =>
      have hss : (env k d t).sides = some [.own] := by simp [Env.sides, hpr]
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, -, ss, hss', _, -, _, -, us, hus, rfl, -⟩ := hs
      rw [hss] at hss'; cases hss'
      refine ⟨fun st hst b hb => ?_, fun u hu b hb hw l hl => ?_⟩
      · simp only [List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
      obtain ⟨_, -, he⟩ := mapM_mem hus u hu
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := he
      obtain rfl : c = .own := by simpa using List.mem_of_getElem? hc
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨⟨⟨fp, _⟩, _⟩, hm, rfl⟩ := List.mem_map.1 hb
        cases hw
      · split at hb
        · simp at hb
        · simp at hb; subst hb
          unfold Env.mmaCells at hds
          obtain ⟨_, -, hc⟩ := mapM_mem hds l hl
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
          obtain ⟨_, hloc, rfl⟩ := hc
          exact locate_near rfl hloc
    case commit =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, -, cm, -, _, -, us, hus, rfl, -⟩ := hs
      refine ⟨fun st hst b hb => ?_, fun u hu b hb hw l hl => ?_⟩
      · simp only [List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
      obtain ⟨⟨⟨w, _⟩, _⟩, hx, he⟩ := mapM_mem hus u hu
      have hdw := dests_win _ (List.fst_mem_of_mem_zipIdx hx)
      simp only [or_self] at hdw; subst hdw
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨_, -, _, hm, rfl⟩ := he
      simp only [List.mem_singleton] at hb; subst hb
      exact bytes_near rfl hm l hl
    case prefetchMap =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, -, _, -, rfl, -⟩ := hs
      exact Off.nil
    case tmapAcquire =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, -, _, -, rfl, -⟩ := hs
      exact ⟨by simp, by simp⟩

/-- The state stores, the edits of maps and the output's copies. -/
def storeLines : List Nat := [3779, 3780, 3781, 3782, 3801, 3802, 3803, 3804, 3823, 3824, 3825, 3826, 3845, 3846, 3847, 3848]
def seedLines : List Nat := [5315, 5318, 5321, 5324, 5331, 5334, 5337, 5340, 5347, 5350, 5353, 5356, 6439, 6442, 6445, 6448]
def editLines : List Nat := [5420, 5422, 5423, 5425, 5427, 5429, 5431, 5433, 5434, 5435, 5439, 5441, 5442, 5444, 5446, 5448, 5450, 5452, 5453, 5454, 5458, 5460, 5461, 5463, 5465, 5467, 5469, 5471, 5473, 5475, 6508, 6510, 6513, 6515, 6517, 6519, 6521, 6523, 6525, 6527]
def copyLines : List Nat := [7479, 7482]

theorem lines_tame : (List.range Site.length).all (fun p => tame (line p).2 || (storeLines ++ seedLines ++ editLines ++ copyLines).contains p && (line p).1.isNone) = true := by decide +kernel

namespace History
variable (H : History k d) {t : Thread k} {i : Nat} {r : Rec}

theorem off (hr : (H.runs t)[i]? = some r) (hn : ¬Off d r) :
    (H.st t i).pc ∈ storeLines ++ seedLines ++ editLines ++ copyLines ∧ (line (H.st t i).pc).1 = none := by
  have T := H.st_tape t
  have hlt := T.lt H.setup hr
  have h := List.all_eq_true.1 lines_tame _ (List.mem_range.2 hlt)
  rw [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h
  refine h.resolve_left fun ht => hn ?_
  have hc := T.fetch H.setup hr
  have hs := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
  rcases T.next hr with hv | hf
  · have hv : ∃ u v, step (env k d t) (H.st t i) u v (line (H.st t i).pc).1 (line (H.st t i).pc).2 = some (r, H.st t (i + 1)) := by
      unfold Valid at hv; rw [hc] at hv; exact hv
    rcases post_of_step hv with ⟨-, _, _, h⟩ | ⟨-, rfl, -⟩
    · exact tame_off H.setup (line_is hlt).fits ht h
    · exact Off.nil
  · rw [(hf.of_set hc hs).1]
    exact ⟨fun st hst b hb => by simp at hst; subst hst; simp at hb, by simp⟩

/-- **Who writes a global byte**: a line of the four lists, in its own access or by its unit, with all of its thread's lines before it performed. -/
theorem writer {w : H.E} {l : Loc} (hw : H.X.Writes w) (hi : ¬H.X.IsInit w) (hl : H.X.In w l) (hg : H.X.space l = .global) :
    ∃ (t : Thread k) (i : Nat) (r : Rec), (H.runs t)[i]? = some r ∧ H.Past t i ∧ (H.st t i).pc ∈ storeLines ++ seedLines ++ editLines ++ copyLines ∧ (line (H.st t i).pc).1 = none ∧
      ((∃ (m j : Nat) (b : Access Loc Empty .thread), H.X.ev w = .own t (t, i) m (.acc b) ∧ (r.own[m]?).bind (·[j]?) = some (Ev.acc b) ∧ l ∈ b.fp ∧ b.op.writes) ∨
        ∃ (s : H.E) (c : Access Loc H.E .unit) (u j : Nat) (b : Access Loc Nat .unit), H.X.ev w = .unit s c ∧ (r.unit[u]?).bind (·[j]?) = some b ∧ l ∈ b.fp ∧ b.op.writes ∧ (∃ x, H.X.ev s = .own t (t, i) 0 x)) := by
  have hsp : d.V.spaceOf l = .global := by rw [H.graph.space] at hg; exact hg
  obtain ⟨name, inj, cov, hn, hrest⟩ := id H.graph
  unfold Exec.Writes Exec.acc? at hw
  unfold Exec.In Exec.fp at hl
  cases he : H.X.ev w with
  | init l' v => exact (hi ⟨l', v, he⟩).elim
  | own t q m x =>
    rw [he] at hw hl
    obtain ⟨i, j, rfl, -, hx⟩ := Prog.own_name hn he
    obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
    cases x with
    | acc b =>
      have hw : b.op.writes := by simpa [writes_mapR] using hw
      have hl : l ∈ b.fp := by simpa [Ev.fp] using hl
      have hb := bind_getElem_mem hx
      obtain ⟨st, hst, hj⟩ := hb
      obtain ⟨h1, h2⟩ := H.off hr fun O => O.1 st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj) hw l hl hsp
      exact ⟨t, i, r, hr, H.past_of he, h1, h2, .inl ⟨m, j, b, rfl, hx, hl, hw⟩⟩
    | _ => simp at hw
  | unit s c =>
    rw [he] at hw hl
    obtain ⟨t, i, u, j, r, b, hne, hr, hb, hs, hc⟩ := Prog.unit_name hn he
    have hfp : c.fp = b.fp := congrArg Access.fp hc
    have hwr : b.op.writes := by
      have := congrArg (fun a : Access Loc _ .unit => a.op.writes) hc
      simp only [writes_mapR] at this
      rw [← this]; exact hw
    have hl : l ∈ b.fp := by rw [← hfp]; simpa using hl
    obtain ⟨us, hus, hj⟩ := bind_getElem_mem hb
    obtain ⟨h1, h2⟩ := H.off hr fun O => O.2 us (List.mem_of_getElem? hus) b (List.mem_of_getElem? hj) hwr l hl hsp
    obtain ⟨x, hx⟩ : ∃ x, H.X.ev s = .own t (t, i) 0 x := by
      have h := hn s
      rw [hs] at h
      cases hv : H.X.ev s <;> rw [hv] at h <;> simp only [Prog.evAt, Event.mapE] at h
      · simp [Option.map_eq_some_iff] at h
      · obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
        cases h; exact ⟨_, rfl⟩
      · simp [Option.map_eq_some_iff] at h
    exact ⟨t, i, r, hr, H.past_of hx, h1, h2, .inr ⟨s, c, u, j, b, rfl, hb, hl, hwr, x, hx⟩⟩

end History
end Lachesis.GatedDelta
