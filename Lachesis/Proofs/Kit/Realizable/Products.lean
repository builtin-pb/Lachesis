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
theorem matrixCells_info {R L : Type} {env : Env R L} {tr n i fps} {P : List L → Prop}
    (e : env.matrixCells tr n i = some fps)
    (cell : ∀ a fp, env.bytes (.sp .shared) 2 2 a = some fp → P fp) :
    fps.length = 2 * n ∧ ∀ fp ∈ fps, P fp := by
  unfold Env.matrixCells at e
  suffices fps.length = 2 * (List.range n).length ∧ ∀ fp ∈ fps, P fp by
    rwa [List.length_range] at this
  refine flatMapM_info e ?_
  intro m _ zs hz
  refine ⟨(mapM_getElem? hz).1.trans List.length_finRange, fun fp hfp => ?_⟩
  obtain ⟨_, _, hj⟩ := mapM_mem hz _ hfp
  dsimp only at hj
  split at hj
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp hj
    exact cell _ _ h
  · cases hj

theorem half_round_lt {s q : Int} {v : Nat} (h : Numerics.roundD Float.f16 s q = some v) : v < 2 ^ 16 := by
  have finite (n : Bool) : Float.f16.sign n + Float.f16.maxFin < 2 ^ 16 := by cases n <;> decide
  have inf (n : Bool) : (Float.f16.inf n).all (· < 2 ^ 16) = true := by cases n <;> decide
  unfold Numerics.roundD at h
  extract_lets b at h
  split at h
  · rename_i hb
    rw [← Option.some.inj h]
    split
    · exact Nat.two_pow_pos _
    · exact lt_of_le_of_lt (Nat.add_le_add_left hb _) (finite _)
  · simpa [h] using inf (decide (s < 0))

/-- On a measured path, accumulator and result have one width. -/
theorem sync_lt {elt acc : Float.Fmt} {arch : Nat}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = (Numerics.Key.sync elt acc arch).k }) → Nat →
      Option Nat}
    (hf : (Numerics.Key.sync elt acc arch).check = .ok f)
    {a b : { xs : List Nat // xs.length = (Numerics.Key.sync elt acc arch).k }} {c v : Nat}
    (hc : c < 2 ^ acc.bits) (hv : f [] [] a b c = some v) : v < 2 ^ acc.bits := by
  have paths : acc = Float.f16 ∨ acc = Float.f32 := by
    unfold Numerics.Key.check at hf
    split at hf
    · rename_i p hp
      have hm : (Numerics.Key.sync elt acc arch, p) ∈ Numerics.paths := by
        obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp hp
        rw [he]
        simp
      have hc : acc ∈ Numerics.paths.map (·.1.c) := List.mem_map.mpr ⟨_,hm,rfl⟩
      simp [Numerics.paths] at hc
      tauto
    · cases hf
  obtain ⟨p,rfl⟩ := check_dot hf
  rcases paths with rfl | rfl
  · change v < 2 ^ 16
    unfold Numerics.dot at hv
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨ps,_,ts,_,hv⟩ := hv
    refine foldlM_lt (fun c' y v' hv' => ?_) hc hv
    unfold Numerics.addChunk at hv'
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hv'
    obtain ⟨_,_,h⟩ := hv'
    exact half_round_lt h
  · exact dot_lt rfl hc hv

/-- Four results on a sync instance. The guard remains satisfiable even
when a supplier is absent and the instruction will fault. -/
theorem sync_words {L R : Type} (env : Env R L) (elt acc : Float.Fmt)
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = (Numerics.Key.sync elt acc env.arch).k }) → Nat →
      Option Nat}
    (hf : (Numerics.Key.sync elt acc env.arch).check = .ok f) (cs : List Nat) (i : Offers) :
    ∃ ws : List Nat, ws.length = 4 ∧ (∀ v ∈ ws, v < 2 ^ acc.bits) ∧
      ((mmaSyncOuts env (.sync elt acc env.arch) (f [] []) cs i).all
        (fun es => (es.zip ws).all fun (e, v) => e.all (· == v))) := by
  cases he : mmaSyncOuts env (.sync elt acc env.arch) (f [] []) cs i with
  | none =>
    refine ⟨[0,0,0,0],rfl,?_,rfl⟩
    simp
  | some es =>
    unfold mmaSyncOuts at he
    have le : es.length ≤ 4 := by
      rw [(mapM_getElem? he).1, List.length_zip]
      exact min_le_left _ _
    let fill := List.replicate (4 - es.length) 0
    refine ⟨es.map (·.getD 0) ++ fill,?_,?_,?_⟩
    · simp only [List.length_append,List.length_map,fill,List.length_replicate]
      omega
    · intro v hv
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨e,he',rfl⟩ := List.mem_map.mp h
        rcases e with _ | n
        · exact Nat.two_pow_pos _
        obtain ⟨⟨⟨_,_⟩,j⟩,hm,h⟩ := mapM_mem he _ he'
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
        obtain ⟨_,_,_,_,h⟩ := h
        refine sync_lt hf ?_ h
        obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp (List.of_mem_zip hm).2
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [(List.mem_replicate.mp h).2]
      exact Nat.two_pow_pos _
    · have hz := List.zip_append (l₁ := es) (l₂ := es.map (·.getD 0))
        (r₁ := []) (r₂ := fill) (by simp)
      simp only [List.append_nil, List.zip_nil_left] at hz
      simp only [Option.all_some,hz,List.all_eq_true]
      rintro ⟨e,v⟩ h
      have eq := mem_zip_map h
      subst v
      cases e <;> simp

#print axioms sync_words

end Lachesis.Realizable
