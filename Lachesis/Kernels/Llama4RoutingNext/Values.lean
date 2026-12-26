import Kernels.Llama4RoutingNext.Who

/-! # What the loads before the iterations return: an expert's count, and the tiles before it -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

/-- A thread by its CTA and its number. -/
def Setup.at (h : Setup k d) (t : Thread k) {u : Nat} (hu : u < 128) : Thread k := (t.1, ⟨u, by rw [h.nthreads]; exact hu⟩)

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' σ : Nat} {x : Entry}
include W

theorem cnt_told (ht : t.2.val < experts k) (hg : (ts t)[i]? = some (.did 1)) : ans (A t) 1 = tokensOf k t.2 := by
  have hx : (⟨1, 0, 1, .act (.ld 4 [word k .counts t.2]) (A t 1)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE, ht])
  obtain ⟨e, v, he, hv, hacc⟩ := W.ran_ld hx rfl hg (j := 0) rfl
  have hc0 := given_counts W.set.host
  have hi : t.2.val < Arr.counts.len k := by change _ < 2 * _; omega
  obtain ⟨f, hf, hl⟩ := word_spec W.set hc0 hi
  have := W.first (s := .gl .counts t.2) (n := tokensOf k t.2) he hv (fun l hl => ⟨hc0, hi, hl⟩) (by rw [hf]; simp) (fun j l hj => ?_)
    ((tokensOf_le _).trans_lt (W.set.host.active_lt.trans (by norm_num))) fun t2 i2 fp2 o2 hu => ?_
  · rwa [ans, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD]
  · rw [hf, List.getElem?_map] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨hj4, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
    simp only [List.length_range] at hj4
    rw [List.getElem_range]
    exact KLaunch.Holds.init W.set.admits (W.set.host.counts _ ht).1 hj4 (hl _ hj4)
  · rcases at_counts hu with ⟨-, -, h⟩ | ⟨_, _, -, -, h, -⟩
    · exact h
    · omega

theorem cnt_eq (h : t.2.val < experts k → ∃ i : Nat, (ts t)[i]? = some (.did 1)) : cnt k t.2 (A t) = tokensOf k t.2 := by
  unfold cnt; split
  · rename_i ht; obtain ⟨i, hi⟩ := h ht; exact W.cnt_told ht hi
  · rename_i ht; exact (W.set.host.tokensOf_zero (by omega)).symm

/-- What the lane has heard by the time of its sum `s`. -/
def Heard (ts : Thread k → List Tag) (t : Thread k) (s : Nat) : Prop := (t.2.val < experts k → ∃ i : Nat, (ts t)[i]? = some (.did 1)) ∧ ∀ r < s, ∃ i : Nat, (ts t)[i]? = some (.did (2 + r))

omit W in
theorem shfl_mem (t : Thread k) (B : Nat → List Nat) {s : Nat} (hs : s < 5) :
    ∃ site, (⟨2 + s, 0, 1 + s, .act (.shfl site (part k t.2 B s % 2 ^ 32) (lower (t.2.val % 32) (2 ^ s))) (B (2 + s))⟩ : Entry) ∈ trace k (active k) t B := by
  rcases s with _ | _ | _ | _ | _ | s
  · exact ⟨59, trace_head (by simp [headE])⟩
  · exact ⟨63, trace_head (by simp [headE])⟩
  · exact ⟨67, trace_head (by simp [headE])⟩
  · exact ⟨71, trace_head (by simp [headE])⟩
  · exact ⟨75, trace_head (by simp [headE])⟩
  · omega

omit W in
theorem count_mem (t : Thread k) (B : Nat → List Nat) (ht : t.2.val < experts k) : (⟨1, 0, 1, .act (.ld 4 [word k .counts t.2]) (B 1)⟩ : Entry) ∈ trace k (active k) t B := trace_head (by simp [headE, ht])

/-- What a record of a label of 7 or more, or of a later sum, has behind it. -/
theorem heard_past {σ s : Nat} (hg : (ts t)[i]? = some (.did σ)) (hs : 2 + s ≤ σ) (h5 : s ≤ 5) : Heard ts t s := by
  refine ⟨fun ht => ?_, fun r hr => ?_⟩
  · obtain ⟨j, -, h⟩ := (W.path t).past trace_up hg rfl (count_mem t (A t) ht) rfl (by simp only; omega)
    exact ⟨j, h⟩
  · obtain ⟨_, hm⟩ := shfl_mem t (A t) (s := r) (by omega)
    obtain ⟨j, -, h⟩ := (W.path t).past trace_up hg rfl hm rfl (by simp only; omega)
    exact ⟨j, h⟩

/-- **The sum of a lane after `s` shuffles**: the tiles of the `2 ^ s` lanes up to it, of its warp. -/
theorem part_eq : ∀ s ≤ 5, ∀ t : Thread k, Heard ts t s → part k t.2 (A t) s % 2 ^ 32 = upTo k (t.2.val + 1) - upTo k (t.2.val + 1 - min (2 ^ s) (t.2.val % 32 + 1))
  | 0, _, t, h => by
    have := W.set.host.upTo_lt (t.2 + 1)
    rw [part, W.cnt_eq h.1, W.set.host.up_tokensOf, show min (2 ^ 0) (t.2.val % 32 + 1) = 1 by omega, Nat.add_sub_cancel]
    rw [upTo_succ] at *
    omega
  | s + 1, hs, t, h => by
    have ih := part_eq s (by omega) t ⟨h.1, fun r hr => h.2 r (by omega)⟩
    obtain ⟨i, hi⟩ := h.2 s (by omega)
    obtain ⟨site, hx⟩ := shfl_mem t (A t) (s := s) (by omega)
    obtain ⟨u, hu1, hu2, y, hy, b, bs, hyi, hb, hmt, ⟨i', hi'⟩, has⟩ := W.heard t i _ hx hi _ _ _ _ rfl
    obtain ⟨site', hz⟩ := shfl_mem u (A u) (s := s) (by omega)
    have hyz : y = ⟨2 + s, 0, 1 + s, .act (.shfl site' (part k u.2 (A u) s % 2 ^ 32) (lower (u.2.val % 32) (2 ^ s))) (A u (2 + s))⟩ := by
      rcases Nat.lt_trichotomy y.label (2 + s) with hl | hl | hl
      · have := (trace_counts.lt trace_up hy hz hl).2
        rw [hyi, Item.meets, Act.site_meets, ite_eq_left hb] at this
        simp only at this hmt; omega
      · exact trace_up.eq hy hz hl
      · have := (trace_counts.lt trace_up hz hy hl).2
        simp only [Item.meets, Act.meets] at this hmt; omega
    subst hyz
    have hu := part_eq s (by omega) u (W.heard_past hi' le_rfl (by omega))
    cases hyi
    have hans : ans (A t) (2 + s) = part k u.2 (A u) s % 2 ^ 32 := by rw [ans, has _ _ _ rfl]; rfl
    have hpos : 0 < 2 ^ s := by positivity
    have m1 := upTo_mono (k := k) (show t.2.val + 1 - min (2 ^ (s + 1)) (t.2.val % 32 + 1) ≤ t.2.val + 1 - min (2 ^ s) (t.2.val % 32 + 1) by rw [pow_succ]; omega)
    have m2 := upTo_mono (k := k) (show t.2.val + 1 - min (2 ^ s) (t.2.val % 32 + 1) ≤ t.2.val + 1 by omega)
    have m3 := W.set.host.upTo_lt (t.2 + 1)
    have h32 : 2 ^ s < 32 := by
      have : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsrc : (lower (t.2.val % 32) (2 ^ s)).val = if 2 ^ s ≤ t.2.val % 32 then t.2.val % 32 - 2 ^ s else t.2.val % 32 := by
      unfold lower fin32; simp only; split <;> omega
    rw [hsrc] at hu2
    rw [part, plus, hans, hu]
    split at hu2
    · rename_i hle
      rw [ite_eq_left hle]
      have e1 : u.2.val + 1 = t.2.val + 1 - 2 ^ s := by omega
      have e2 : min (2 ^ s) (t.2.val % 32 + 1) = 2 ^ s := by omega
      rw [e2] at ih m1 m2
      have e3 : t.2.val + 1 - 2 ^ s - min (2 ^ s) (u.2.val % 32 + 1) = t.2.val + 1 - min (2 ^ (s + 1)) (t.2.val % 32 + 1) := by rw [pow_succ]; omega
      rw [e1, e3]
      omega
    · rename_i hle
      rw [ite_eq_right hle]
      have e1 : u.2.val = t.2.val := by omega
      rw [e1, show min (2 ^ s) (t.2.val % 32 + 1) = min (2 ^ (s + 1)) (t.2.val % 32 + 1) by rw [pow_succ]; omega]
      omega

/-- **The sums of the warps**, as every thread loads them. -/
theorem temp_told (hg : (ts t)[i]? = some (.did 9)) {j : Nat} (hj : j < 4) : (A t 9).getD j 0 = upTo k (32 * j + 32) - upTo k (32 * j) := by
  have hx : (⟨9, 1, 7, .act (.ld 4 [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3]) (A t 9)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE])
  have hf : [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3][j]? = some (sh tempVar t.1 j) := by
    rcases j with _ | _ | _ | _ | j <;> first | rfl | omega
  obtain ⟨e, v, he, hv, hacc⟩ := W.ran_ld hx rfl hg hf
  have hr := W.round_of hx (.inl hg)
  let u : Thread k := W.set.at t (u := 32 * j + 31) (by omega)
  have hu : u.2.val = 32 * j + 31 := rfl
  have hy : (⟨7, 0, 6, .act (.st (sh tempVar u.1 (u.2 / 32)) (part k u.2 (A u) 5 % 2 ^ 32)) (A u 7)⟩ : Entry) ∈ trace k (active k) u (A u) := trace_head (by simp [headE, hu])
  obtain ⟨i', hi'⟩ := W.done_by (t := u) (t' := t) rfl (m := 0) (by rw [hr]; exact Nat.one_pos) hy rfl le_rfl
  have hs := W.part_eq 5 le_rfl u (W.heard_past hi' (by simp) le_rfl)
  rw [hu, show min (2 ^ 5) ((32 * j + 31) % 32 + 1) = 32 by omega, show 32 * j + 31 + 1 - 32 = 32 * j by omega] at hs
  rw [← show 32 * j + 31 + 1 = 32 * j + 32 by rfl, ← hs]
  have hq : u.2.val / 32 = j := by omega
  refine W.last (s := .sh .temp t.1 j) he hacc hv hy (by rw [hq]; rfl) hi' (Nat.mod_lt _ (by norm_num)) rfl (by rw [hr]; exact Nat.one_pos) (fun l hl => hl) rfl fun t2 i2 fp2 o2 hu2 ho => ?_
  rcases at_temp hu2 with ⟨h1, h2, h3, h4, h5⟩ | ⟨-, -, h⟩
  · have : t2 = u := Prod.ext (Fin.ext h1.symm) (Fin.ext (by rw [hu]; omega))
    exact ⟨Fin.ext h1.symm, .inr (.inr ⟨this, h5⟩)⟩
  · rw [ho] at h; cases h

/-- **An expert's first tile** is after those of the experts before it. -/
theorem off_eq (hg : (ts t)[i]? = some (.did 9)) : off k t.2 (A t) = upTo k t.2 := by
  have h0 := W.temp_told hg (j := 0) (by omega)
  have h1 := W.temp_told hg (j := 1) (by omega)
  have h2 := W.temp_told hg (j := 2) (by omega)
  have hh := W.heard_past hg (s := 5) (by omega) le_rfl
  have hs := W.part_eq 5 le_rfl t hh
  have hp0 : part k t.2 (A t) 0 = tilesOf k t.2 := by rw [part, W.cnt_eq hh.1, W.set.host.up_tokensOf]
  have ht := W.set.tid t
  have hsucc := upTo_succ (k := k) t.2
  have hlt := W.set.host.upTo_lt (t.2 + 1)
  have m0 := upTo_mono (k := k) (show 0 ≤ 32 by omega)
  have m1 := upTo_mono (k := k) (show 32 ≤ 64 by omega)
  have m2 := upTo_mono (k := k) (show 64 ≤ 96 by omega)
  have l3 := W.set.host.upTo_lt 96
  have hw := upTo_mono (k := k) (show 32 * (t.2.val / 32) ≤ t.2.val by omega)
  have e0 : upTo k 0 = 0 := rfl
  have e5 : t.2.val + 1 - min (2 ^ 5) (t.2.val % 32 + 1) = 32 * (t.2.val / 32) := by omega
  rw [e5] at hs
  unfold off offset
  rw [h0, h1, h2, hp0]
  generalize part k t.2 (A t) 5 = p5 at *
  simp only [Nat.mul_zero, Nat.zero_add, e0, Nat.sub_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at *
  have e0 : upTo k 0 = 0 := rfl
  have hfirst : (if t.2.val / 32 = 0 then 0 else if t.2.val / 32 = 3 then ((upTo k 64 - upTo k 32 + upTo k 32) % 2 ^ 32 + (upTo k 96 - upTo k 64)) % 2 ^ 32
      else if t.2.val / 32 = 2 then (upTo k 64 - upTo k 32 + upTo k 32) % 2 ^ 32 else upTo k 32) = upTo k (32 * (t.2.val / 32)) := by
    have : t.2.val / 32 = 0 ∨ t.2.val / 32 = 1 ∨ t.2.val / 32 = 2 ∨ t.2.val / 32 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> simp only [↓reduceIte, Nat.reduceMul, OfNat.one_ne_ofNat, Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;> omega
  rw [hfirst]
  have hsecond : (if t.2.val % 32 = 0 then 0 else ofInt 32 ((p5 : Int) - tilesOf k t.2)) = upTo k t.2 - upTo k (32 * (t.2.val / 32)) := by
    split
    · rename_i h; rw [show 32 * (t.2.val / 32) = t.2.val by omega, Nat.sub_self]
    · clear hfirst h0 h1 h2 hh hp0 m0 m1 m2 l3 e0 e5
      unfold ofInt; omega
  rw [hsecond]
  omega

end World
#print axioms World.off_eq
end Lachesis.Llama4RoutingNext
