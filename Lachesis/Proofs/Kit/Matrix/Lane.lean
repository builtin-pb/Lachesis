import Proofs.Kit.Matrix.Cells
import Proofs.Kit.Kit

/-!
# Lane transfers

A `.32x32b` unit has one singleton access per register, in the same order. The issue comes before the rendezvous, so a step whose meeting check fails still starts its unit. Here the exact steps with successful meetings give both an existence proof and a reading of the record of any unfaulted step.
-/

namespace Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {c t a j x o h : Nat} {s s' : TState Reg} {r : StepOut Loc}

/-- One fragment in a lane, using the read choices or the list of source values in register order. -/
def fragment {α : Type} (c t a : Nat) (xs : List α) (op : α → Op Nat .unit) : List (Access Loc Nat .unit) :=
  (((List.range xs.length).map fun k => .cell c (t % 128) (a+k) : List Loc).zip xs).map fun (l,v) => ⟨[l], op v⟩

theorem fragment_length {α : Type} (xs : List α) (op : α → Op Nat .unit) :
    (fragment c t a xs op).length = xs.length := by simp [fragment]

theorem fragment_at {α : Type} {xs : List α} {op : α → Op Nat .unit} {y : Access Loc Nat .unit} :
    (fragment c t a xs op)[j]? = some y ↔
      ∃ v, xs[j]? = some v ∧ y = ⟨[.cell c (t % 128) (a+j)], op v⟩ := by
  by_cases hj : j < xs.length
  · simp [fragment, hj, eq_comm]
  · rw [List.getElem?_eq_none (by rw [fragment_length]; omega), List.getElem?_eq_none (by omega : xs.length ≤ j)]
    simp

theorem fragment_has {α : Type} {xs : List α} {op : α → Op Nat .unit} (hj : j < xs.length) :
    ∃ v, xs[j]? = some v ∧
      (fragment c t a xs op)[j]? = some ⟨[.cell c (t % 128) (a+j)], op v⟩ :=
  ⟨xs[j], List.getElem?_eq_getElem hj, fragment_at.mpr ⟨_, List.getElem?_eq_getElem hj, rfl⟩⟩

section Load

variable {ds : List Reg} {b : Src Reg} {mt : Meet} {vs : List (Val × Nat)}
  (hb : s.val (ℓ.env d c t) b = some x)
  (ha : (x+o) % 2^32 = 2^16 * (32 * (t / 32 % 4)) + a) (hc : a + ds.length ≤ 512)

include hb ha hc

theorem tc_load (hv : vs.length = ds.length) (hl : ∀ v ∈ vs, Loaded 4 v.1 v.2)
    (hm : (MeetOk s mt.1 && ArgOk ((x+o) % 2^32) mt.1) = true) :
    let dst := (ds.zip (vs.map (·.2))).foldl (fun p (r,n) => p.set r n) s
    Instr.step (ℓ.env d c t) s (.tcLd .s32x32b false ds b o h) (mt, vs) =
      some (⟨[.issue .tcLd] :: syncEvs (ℓ.env d c t) s ((x+o) % 2^32) false mt,
        [fragment c t a vs fun v => .read .weak (.feed .tmem) v.1]⟩,
        { dst with meets := dst.meets + 1 }.adv) := by
  have he := locate_lane ℓ d c t h hc
  rw [← ha] at he
  simp only [Instr.step, Option.bind_eq_bind, hb, tmemAt_zero_row, he, Option.bind_some, guard, List.length_map,
    List.length_range]
  rw [ite_eq_left ⟨hv, hl⟩]
  simp only [tcIssue]
  rw [meetStep_some (by rfl) rfl hm]
  simp only [fragment, hv, tcPack]
  rfl

theorem tc_load_step (hs : Instr.step (ℓ.env d c t) s (.tcLd .s32x32b false ds b o h) (mt, vs) = some (r,s'))
    (hf : s'.fault = false) :
    vs.length = ds.length ∧ (∀ v ∈ vs, Loaded 4 v.1 v.2) ∧
    r = ⟨[.issue .tcLd] :: syncEvs (ℓ.env d c t) s ((x+o) % 2^32) false mt,
      [fragment c t a vs fun v => .read .weak (.feed .tmem) v.1]⟩ ∧
    let dst := (ds.zip (vs.map (·.2))).foldl (fun p (r,n) => p.set r n) s
    s' = { dst with meets := dst.meets + 1 }.adv := by
  obtain ⟨x',he,_,hc',hv,hl,hi⟩ := tcLdStep_cases hs
  rw [hb] at he
  cases he
  replace hv : vs.length = ds.length := by simpa using hv.trans (tcCells_length hc')
  rcases tcIssue_cases hi with ⟨hm, _, _⟩ | ⟨_, _, rfl⟩
  · rw [tc_load hb ha hc hv hl hm] at hs
    cases hs
    exact ⟨hv,hl,rfl,rfl⟩
  · cases hf

theorem tc_load_some (h : Nat) :
    ∃ vs r s', Instr.step (ℓ.env d c t) s (.tcLd .s32x32b false ds b o h) vs = some (r,s') := by
  let vs : List (Val × Nat) := List.replicate ds.length (.num 0,0)
  have hv : vs.length = ds.length := List.length_replicate
  have hl : ∀ v ∈ vs, Loaded 4 v.1 v.2 := by
    intro v hv
    have : v = (.num 0, 0) := (List.mem_replicate.mp hv).2
    subst v
    exact rfl
  exact ⟨(⟨fun _ => none, .num 0, .num 0⟩,vs), _, _, tc_load hb ha hc hv hl rfl⟩

end Load

section Store

variable {xs : List (Src Reg)} {b : Src Reg} {mt : Meet} {ws : List Nat}
  (hb : s.val (ℓ.env d c t) b = some x)
  (ha : (x+o) % 2^32 = 2^16 * (32 * (t / 32 % 4)) + a) (hc : a + xs.length ≤ 512)
  (hw : xs.mapM (s.val (ℓ.env d c t)) = some ws)

include hb ha hc hw

theorem tc_store (hm : (MeetOk s mt.1 && ArgOk ((x+o) % 2^32) mt.1) = true) :
    Instr.step (ℓ.env d c t) s (.tcSt .s32x32b false b o h xs) mt =
      some (⟨[.issue .tcSt] :: syncEvs (ℓ.env d c t) s ((x+o) % 2^32) false mt,
        [fragment c t a ws fun w => .write .weak (w % 2^32)]⟩,
        { s with meets := s.meets + 1 }.adv) := by
  have he := locate_lane ℓ d c t h hc
  rw [← ha] at he
  simp only [Instr.step, Option.bind_eq_bind, hb, tmemAt_zero_row, he, hw, Option.bind_some, tcIssue]
  rw [meetStep_some (by rfl) rfl hm]
  simp only [fragment, (mapM_getElem? hw).1, flatMap_tcUnpack_false, List.zip_map_right, List.map_map]
  rfl

theorem tc_store_step (hs : Instr.step (ℓ.env d c t) s (.tcSt .s32x32b false b o h xs) mt = some (r,s'))
    (hf : s'.fault = false) :
    r = ⟨[.issue .tcSt] :: syncEvs (ℓ.env d c t) s ((x+o) % 2^32) false mt,
      [fragment c t a ws fun w => .write .weak (w % 2^32)]⟩ ∧ s' = { s with meets := s.meets + 1 }.adv := by
  have he := locate_lane ℓ d c t h hc
  rw [← ha] at he
  simp only [Instr.step, Option.bind_eq_bind, hb, tmemAt_zero_row, he, hw, Option.bind_some] at hs
  rcases tcIssue_cases hs with ⟨-, rfl, rfl⟩ | ⟨-, -, rfl⟩
  · simp [fragment, (mapM_getElem? hw).1, flatMap_tcUnpack_false, List.zip_map_right]
  · cases hf

theorem tc_store_some (h : Nat) :
    ∃ mt r s', Instr.step (ℓ.env d c t) s (.tcSt .s32x32b false b o h xs) mt = some (r,s') :=
  ⟨⟨fun _ => none, .num 0, .num 0⟩, _, _, tc_store hb ha hc hw rfl⟩

end Store

theorem tc_wait_step {b : Bool} {mt : Meet} {env : Env Reg Loc}
    (hs : Instr.step env s (.tcWait b) mt = some (r,s')) (hf : s'.fault = false) :
    r = ⟨syncEvs env s 0 false mt ++ [[.asyncWait (if b then .tcSt else .tcLd)]], []⟩ ∧
    s' = { s with meets := s.meets + 1 }.adv := by
  rw [Instr.step] at hs
  rcases meetStep_cases hs with ⟨-, h⟩ | ⟨-, -, rfl⟩
  · exact h
  · cases hf

end Lachesis.Front
