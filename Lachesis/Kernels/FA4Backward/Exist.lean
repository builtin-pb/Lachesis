import Kernels.FA4Backward.Contract
import Proofs.Exist.Ended

/-! # From safety to a complete execution of the five launches

The launch theorem asks where a copy instruction gets its tensor map after
an arbitrary prefix. Here the seven addresses are fixed by the text. Remove
the launch's start wait and the program's renaming of locations to apply
the register invariant on the original body.
-/

namespace Lachesis.Backward
open Front Exist.PlacedMaps

/-- Parameters 14 through 20. Slot zero precedes the parameters. -/
def mapPlaces : List Nat :=
  (List.range 7).map fun i => paramGeneric + slotSize * (15+i)

private theorem placed (c : Call) (n : Nat) (hn : n ∈ mapPlaces) :
    (c.maps.lookup n).isSome := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [show List.range 7 = [0,1,2,3,4,5,6] from rfl] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem elements (c : Call) (p : Nat × Tmap) (hp : p ∈ c.maps)
    (a : Axis) (he : p.2.axes.head? = some a) : a.stride ≤ 16 := by
  simp only [Call.maps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    change some (⟨128,2,64,1⟩ : Axis) = some a at he <;> cases he <;> decide

private theorem own_run {S : Launches} {t : S.Thread} {s : TState Reg}
    {rs : List (StepOut (Option Nat × Loc))} {x : Guard Reg × Instr Reg}
    (chk : checks S.launches[t.1].d) (plain : S.launches[t.1].multi = [])
    (run : Run (S.prog.env t) (S.prog.env t).start rs s)
    (line : S.launches[t.1].d.body[s.pc]? = some x)
    (wait : x ≠ (none, .asyncWait .start)) (bra : ∀ n, x ≠ (none, .bra n)) :
    let e := (S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2
    ∃ rs', Run e e.start rs' s := by
  let e := (Launches.own S.launches[t.1]).env t.2
  have ren : Pair.Renames (fun l => (some t.1.val, l))
      (Launches.late S.launches[t.1] e).pair (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [Launches.env_own t] at run
  obtain ⟨_, hr, _⟩ := (Rename.run (e := Launches.late S.launches[t.1] e) ren).mp run
  have ends : e.Ends := by
    simp only [checks, Bool.and_eq_true] at chk
    have ne : S.launches[t.1].d.body ≠ [] := by simpa using chk.1.1.2
    exact Env.ends (e := e) chk.1.1.1 (List.length_pos_iff.mpr ne)
  have line' : (Launches.late S.launches[t.1] e).code[s.pc]? = some x := by
    change e.code[s.pc]? = some x at line
    unfold Launches.late
    split
    · exact line
    · simp only [startAfter, List.getElem?_append_left (List.getElem?_eq_some_iff.mp line).1, line]
  obtain ⟨_, hr', _⟩ := Launches.late_run ends hr line' wait (bra _)
  unfold e at hr'
  rw [Launches.own_plain plain] at hr'
  exact ⟨_, hr'⟩

open private fix_run lit_val from Proofs.Kit.Realizable in
private theorem uses_placed {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {s : TState Reg} {rs : List (StepOut Loc)} {C : List (Nat × Nat)} {as : List Nat}
    {L : Type} {env : Env Reg L} {g dw sw dst src sz mb cm two n}
    (h : mapsAt C as d) (hl : ∀ n ∈ as, (ℓ.maps.lookup n).isSome)
    (hr : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s)
    (line : d.body[s.pc]? = some (g, .cpBulk dw sw dst src sz mb cm two))
    (tile : ∀ k, sz ≠ .bytes k)
    (addr : s.val env (if sw = .sp .global then src else dst) = some n) :
    (ℓ.maps.lookup n).isSome := by
  have start : ∀ r m, C.lookup r = some m → ∀ v, ((ℓ.prog d).env t).start.regs r = some v → v = m := by
    intro r m hk v hv
    have hs := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 r
    simp only [List.mem_range, beq_iff_eq] at hs
    have : ¬ r < d.sregs.length := fun hr => by simp [hs hr] at hk
    simp [Env.start, KLaunch.prog, KLaunch.env, threadEnv, List.getElem?_eq_none (Nat.le_of_not_lt this)] at hv
  have hf := fix_run (t := t) h start hr
  have hb := (Bool.and_eq_true _ _ ▸ h).2
  have hc := List.all_eq_true.mp hb _ (List.mem_of_getElem? line)
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with hc | hc
  · cases sz <;> simp_all
  cases hn : lit (C.lookup ·) (if sw = .sp .global then src else dst) with
  | none => simp [hn] at hc
  | some m =>
    simp only [hn, Option.any_some, List.contains_iff_mem] at hc
    rw [lit_val hf hn addr]
    exact hl m hc

private theorem decoded_mem {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil] at h
    have : [] = ys := Except.ok.inj h
    simp [← this]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error => rw [hx] at h; cases h
    | ok z =>
      rw [hx] at h
      cases hr : xs.mapM f with
      | error => rw [hr] at h; cases h
      | ok zs =>
        rw [hr] at h
        have : z :: zs = ys := Except.ok.inj h
        rw [← this]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x,hx⟩
        · exact ih hr y hy

/-- All obligations besides safety are checks of the four decoded texts.
Only the second text uses maps. The last serves both dK and dV. -/
theorem runs_of_safe {S : Launches} {ds : List KDecoded} {texts : List String}
    (hc : Contract S ds) (ha : S.Admits ds)
    (decoded : texts.mapM (decodeKernelText · (dependent := true)) = .ok ds)
    (checked : ∀ d ∈ ds, checks d)
    (fixed : ∀ (j : Nat) d, ds[j]? = some d → ∃ C, mapsAt C (if j = 1 then mapPlaces else []) d)
    (safe : S.prog.Safe) : Realizable S.prog := by
  obtain ⟨c,a,m,q,k,v,hs,hd,kv,call⟩ := hc
  have maps (g : Launched) (hg : g ∈ [a,m,q,k,v]) :
      ∃ C as, mapsAt C as g.d ∧ ∀ n ∈ as, (g.ℓ.maps.lookup n).isSome := by
    rw [hd] at fixed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg|hg|hg|hg|hg <;> subst g
    · obtain ⟨C,h⟩ := fixed 0 a.d rfl
      exact ⟨C,[],h,by simp⟩
    · obtain ⟨C,h⟩ := fixed 1 m.d rfl
      rw [call.main.maps]
      exact ⟨C,mapPlaces,h,placed c⟩
    · obtain ⟨C,h⟩ := fixed 2 q.d rfl
      exact ⟨C,[],h,by simp⟩
    · obtain ⟨C,h⟩ := fixed 3 k.d rfl
      exact ⟨C,[],h,by simp⟩
    · obtain ⟨C,h⟩ := fixed 3 k.d rfl
      rw [kv]
      exact ⟨C,[],h,by simp⟩
  refine Launches.realizable ha (decoded_mem decoded) checked ?_ ?_ ?_ safe
  · intro j hj p hp
    rw [hs] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with hj|hj|hj|hj|hj <;> subst j
    · rw [call.pre.maps] at hp; cases hp
    · rw [call.main.maps] at hp; exact elements c p hp
    · rw [call.dq.maps] at hp; cases hp
    · rw [call.dk.maps] at hp; cases hp
    · rw [call.dv.maps] at hp; cases hp
  · intro j hj
    rw [hs] at hj
    rw [(call.common j hj).2.2.2.1]
    exact fun _ _ _ _ h => h
  · intro _ _ _ _ _ _ t s _ _ run _ g dw sw dst src sz mb cm two n line tile _ addr
    have mem : S.launches[t.1] ∈ S.launches := List.getElem_mem _
    have chk := checked _ (ha.2.1 _ mem).1
    have mem : S.launches[t.1] ∈ [a,m,q,k,v] := by rw [← hs]; exact mem
    obtain ⟨C,as,h,hl⟩ := maps _ mem
    obtain ⟨_,hr⟩ := own_run (t := t) chk (call.common _ mem).2.2.2.2.1 run line (by simp) (by simp)
    exact uses_placed (t := t.2) h hl hr line tile addr

end Lachesis.Backward
#print axioms Lachesis.Backward.runs_of_safe
