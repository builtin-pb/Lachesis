import Proofs.Kit.Kit

/-!
# Matrix instructions at a warp meeting

A matrix load or store gets its cells from the addresses supplied at
the meeting. For a synchronous multiply each lane can choose result
words for the actual inputs, keeping MMA-Sim's value when defined.
-/

namespace Lachesis.Realizable

open Front

/-- Each register uses two cells. Both are two-byte accesses to shared
memory, so any fact about those accesses holds for every cell. -/
theorem matrixCells_info {R L : Type} {env : Env R L} {k tr n i fps} {P : List L → Prop}
    (e : env.matrixCells k tr n i = some fps)
    (cell : ∀ a fp, env.bytes (.sp .shared) k k a = some fp → P fp) :
    fps.length = 4 / k * n ∧ ∀ fp ∈ fps, P fp := by
  unfold Env.matrixCells at e
  suffices fps.length = 4 / k * (List.range n).length ∧ ∀ fp ∈ fps, P fp by
    rwa [List.length_range] at this
  refine flatMapM_info e ?_
  intro m _ zs hz
  refine ⟨(mapM_getElem? hz).1.trans List.length_range, fun fp hfp => ?_⟩
  obtain ⟨_, _, hj⟩ := mapM_mem hz _ hfp
  dsimp only at hj
  split at hj
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp hj
    exact cell _ _ h
  · cases hj

/-- An `f16`, `f32` or `f64` encoding's finite values, infinities and canonical NaN are words of its width. -/
private theorem fmt_lt {f : Float.Fmt} (hf : f = Float.f16 ∨ f = Float.f32 ∨ f = Float.f64) :
    (∀ n x, x ≤ f.maxFin → f.sign n + x < 2 ^ f.bits) ∧ (∀ n v, f.inf n = some v → v < 2 ^ f.bits) ∧
      f.canon < 2 ^ f.bits := by
  have : (∀ n, f.sign n + f.maxFin < 2 ^ f.bits) ∧ (∀ n, (f.inf n).all (· < 2 ^ f.bits)) ∧ f.canon < 2 ^ f.bits := by
    rcases hf with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨hs, hi, hc⟩ := this
  exact ⟨fun n x hx => lt_of_le_of_lt (Nat.add_le_add_left hx _) (hs n), fun n v h => by simpa [h] using hi n, hc⟩

/-- A rounding into `f16`, `f32` or `f64` gives a word of its width. -/
theorem round_lt {f : Float.Fmt} (hf : f = Float.f16 ∨ f = Float.f32 ∨ f = Float.f64) {m : Float.Mode} {ftz sf : Bool} {e : Float.Ex}
    {v : Nat} (h : f.round m ftz sf e = some v) : v < 2 ^ f.bits := by
  obtain ⟨hs, hi, hc⟩ := fmt_lt hf
  have hl : f.low = 0 := by rcases hf with rfl | rfl | rfl <;> rfl
  cases e <;> simp only [Float.Fmt.round, hl, pow_zero, mul_one, Option.map_id'] at h <;> split_ifs at h
  all_goals (try (simp only [Option.some.injEq] at h; subst h))
  all_goals first
    | exact hc
    | exact hs _ _ (by omega)
    | exact lt_of_le_of_lt (Nat.le_add_left _ _) (hs true _ le_rfl)
    | exact hi _ _ h

/-- D's rounding (`Numerics.roundD`) into a type a measured `mma.sync` path gives (`f16`, `f32`, `f64`, `s32`) is a word
of its width. -/
theorem roundD_lt {sat : Bool} {d : Numerics.Elt}
    (hd : d ∈ ([Float.f16, Float.f32, Float.f64, Numerics.s32] : List Numerics.Elt))
    {s q : Int} {v : Nat} (h : Numerics.roundD sat d s q = some v) : v < 2 ^ d.bits := by
  cases d with
  | fl f =>
    obtain ⟨hs, hi, -⟩ := fmt_lt (by simpa [Numerics.s32] using hd)
    simp only [Numerics.roundD] at h
    split_ifs at h
    all_goals (try (simp only [Option.some.injEq] at h; subst h))
    all_goals first
      | exact Nat.two_pow_pos _
      | exact hs _ _ (by omega)
      | exact hi _ _ h
  | int _ w =>
    obtain ⟨-, rfl⟩ : _ ∧ w = 32 := by simpa [Numerics.s32] using hd
    simp only [Numerics.roundD, Option.some.injEq] at h
    subst h
    show _ < 2 ^ 32
    omega

/-- A measured path's D types (`Numerics.paths`). -/
private theorem paths_d :
    ∀ e ∈ Numerics.paths, e.1.d ∈ ([Float.f16, Float.f32, Float.f64, Numerics.s32] : List Numerics.Elt) := by
  decide +kernel

/-- **A measured `mma.sync` path's D element is a word of D's width** (`Key.check`: `dot` rounds every chunk into D,
`fmaChain` every step, and `fp8Sync` its last sum), from a C element of that width. -/
theorem sync_lt {a b acc : Numerics.Elt} {m k : Nat} {sat : Bool} {arch : Nat}
    {f : List Nat → List Nat → (u w : { xs : List Nat // xs.length = (Numerics.Key.sync a b acc m k sat arch).k }) →
      Nat → Option Nat}
    (hf : (Numerics.Key.sync a b acc m k sat arch).check = .ok f)
    {u w : { xs : List Nat // xs.length = (Numerics.Key.sync a b acc m k sat arch).k }} {c v : Nat}
    (hc : c < 2 ^ acc.bits) (hv : f [] [] u w c = some v) : v < 2 ^ acc.bits := by
  have hd {o} (hp : Numerics.paths.lookup (Numerics.Key.sync a b acc m k sat arch) = some o) :
      acc ∈ ([Float.f16, Float.f32, Float.f64, Numerics.s32] : List Numerics.Elt) := by
    simpa [Numerics.Key.sync] using paths_d _ (paths_mem hp)
  unfold Numerics.Key.check at hf
  split at hf
  · rename_i p hp
    cases hf
    unfold Numerics.dot at hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, _, -, hv⟩ := hv
    refine foldlM_lt (fun c' y v' hv' => ?_) hc hv
    unfold Numerics.addChunk at hv'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
    obtain ⟨_, -, hv'⟩ := hv'
    exact roundD_lt (hd hp) hv'
  · rename_i hp
    cases hf
    have h := hd hp
    cases acc with
    | int => simp [Numerics.fmaChain, Numerics.Key.sync] at hv
    | fl d =>
      simp only [Numerics.fmaChain, Numerics.Key.sync] at hv
      refine foldlM_lt (fun c' ⟨_, _⟩ v' hv' => ?_) hc hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
      obtain ⟨_, -, hv'⟩ := hv'
      exact round_lt (by simp [Numerics.s32] at h; tauto) hv'
  · rename_i hp
    cases hf
    have h := hd hp
    cases acc with
    | int => simp [Numerics.fp8Sync, Numerics.Key.sync] at hv
    | fl d =>
      simp only [Numerics.fp8Sync, Numerics.Key.sync] at hv
      split at hv
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_, -, _, -, _, -, _, -, _, -, hv⟩ := hv
        exact round_lt (by simp [Numerics.s32] at h; tauto) hv
      · cases hv
  · cases hf

private theorem half_input (w : Nat) (cs : List Nat) (j : Nat) :
    ((cs.flatMap fun y => (List.range (max 32 w / w)).map fun i => bits y (w * i) w).getD j 0) < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD]
  generalize h : (List.flatMap _ _)[j]? = z
  cases z with
  | none => exact Nat.two_pow_pos _
  | some n =>
    have hn := List.mem_of_getElem? h
    simp only [List.mem_flatMap,List.mem_map] at hn
    obtain ⟨_,_,_,_,rfl⟩ := hn
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A measured `mma.sync` path has 8 or 16 rows (`Numerics.paths`). -/
private theorem paths_rows : ∀ e ∈ Numerics.paths,
    (match e.1.instr with | .sync m => m == 8 || m == 16 | .tc => true) = true := by
  decide +kernel

/-- An `mma.sync` with arithmetic has 8 or 16 rows (`Key.check`, `paths`). -/
theorem sync_rows {a b acc : Numerics.Elt} {m k : Nat} {sat : Bool} {arch : Nat}
    {f : List Nat → List Nat → (u w : { xs : List Nat // xs.length = (Numerics.Key.sync a b acc m k sat arch).k }) →
      Nat → Option Nat}
    (hf : (Numerics.Key.sync a b acc m k sat arch).check = .ok f) : m = 8 ∨ m = 16 := by
  unfold Numerics.Key.check at hf
  split at hf
  all_goals first
    | (cases hf; done)
    | (rename_i hp
       simpa [Numerics.Key.sync] using paths_rows _ (paths_mem hp))

/-- `m / 4` results on a sync instance (`m` is 8 or 16, `sync_rows`). The guard remains satisfiable even when a
supplier is absent and the instruction will fault. -/
theorem sync_words {L R : Type} (env : Env R L) {m k : Nat} {a b acc : Numerics.Elt} {sat : Bool}
    {f : List Nat → List Nat → (u w : { xs : List Nat // xs.length = (Numerics.Key.sync a b acc m k sat env.arch).k }) →
      Nat → Option Nat}
    (hf : (Numerics.Key.sync a b acc m k sat env.arch).check = .ok f) (cs : List Nat) (i : Offers) :
    ∃ ws : List Nat, ws.length = m / 4 ∧ (∀ v ∈ ws, v < 2 ^ acc.bits) ∧
      ((mmaSyncOuts env m (.sync a b acc m k sat env.arch) (f [] []) cs i).all
        (fun es => (es.zip ws).all fun (e, v) => e.all (· == v))) := by
  have hm := sync_rows hf
  cases he : mmaSyncOuts env m (.sync a b acc m k sat env.arch) (f [] []) cs i with
  | none => exact ⟨List.replicate (m / 4) 0, List.length_replicate, by simp, rfl⟩
  | some es =>
    unfold mmaSyncOuts at he
    refine ⟨es.map (·.getD 0),?_,?_,?_⟩
    · rw [List.length_map,(mapM_getElem? he).1]
      rcases hm with rfl | rfl <;> rfl
    · intro v hv
      obtain ⟨_ | n,h,rfl⟩ := List.mem_map.mp hv
      · exact Nat.two_pow_pos _
      obtain ⟨⟨⟨_,_⟩,j⟩,_,h⟩ := mapM_mem he _ h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact sync_lt hf (half_input _ cs j) h
    · simp only [Option.all_some,List.all_eq_true]
      rintro ⟨e,v⟩ h
      have eq := mem_zip_map h
      subst v
      cases e <;> simp

#print axioms sync_words

end Lachesis.Realizable
