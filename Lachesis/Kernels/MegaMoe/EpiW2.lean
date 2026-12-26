import Kernels.MegaMoe.EpiW

/-! # Who touches the epilogue's bytes: copies, the matrix unit, and all other lines -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- A copy out of shared memory through a map is one of the three of the epilogue. -/
theorem cp_tiles : ((List.range len).all fun p => match line p with
  | (_, .cpBulk (.sp .global) (.sp .shared) _ _ (.bytes _) _ _ _) => true
  | (_, .cpBulk (.sp .global) (.sp .shared) ..) => inUse p
  | (_, .cpBulk _ (.sp .global) ..) => true
  | (_, .cpBulk ..) => false
  | _ => true) = true := by decide +kernel

/-- What a copy moves out of a block's shared memory, or into the pair's, lies in the room that the line names. -/
theorem copy_at {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line (W.pc t i) = (none, .cpBulk dw sw dst src sz mb none false)) {w : Bool} {fp : List Loc} (hh : Holds rc fp w) {c o : Nat} (hm : sm c o ∈ fp) (ho : Ours o) :
    inUse (W.pc t i) = true ∨ (within lateL (W.pc t i) = true ∧ o < 37888) := by
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  have hb := List.all_eq_true.1 bulks _ (List.mem_range.2 hlen)
  unfold bulkOk at hb
  rw [hl] at hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, Option.isNone_none, Bool.not_false, true_and] at hb
  obtain ⟨h24, hb⟩ := hb
  -- a copy of bytes has at most as many as the line says
  have hbyte : ∀ {M : Option Tmap} {x : Src Nat} {vd vs : Nat} {ps : List (Option Nat × Nat)}, sz = .bytes x → (env k d t).copies (W.st t i) dw sw vd vs M (.bytes x) = some ps → ∀ p ∈ ps, ∃ j < bulkSz (W.pc t i), p = (some (vs + j), vd + j) := by
    intro M x vd vs ps hsz h4 p h6
    subst hsz
    have h3 := List.all_eq_true.1 bulkSz_ok _ (List.mem_range.2 hlen)
    rw [hl] at h3
    simp only [Option.any_eq_true] at h3
    obtain ⟨tm, h13, h14⟩ := h3
    obtain ⟨σ, h15, -⟩ := tried hil hp h24 h14
    rw [ble_dec, decide_eq_true_eq] at h15
    unfold Env.copies at h4
    replace h4 := bind_iff.1 h4; obtain ⟨kv, h16, h4⟩ := h4
    rw [rd_ok N.win N.lt32 N.on.2 h13] at h16
    cases h16
    replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
    cases h4
    obtain ⟨j, h17, rfl⟩ := List.mem_map.1 h6
    exact ⟨j, lt_of_lt_of_le (List.mem_range.1 h17) h15, rfl⟩
  have use : ∀ {q : Src Nat} {n v j c' : Nat}, (q, n) ∈ spans (W.pc t i) → (W.st t i).val (env k d t) q = some v → j < n → v + j = adr c' o → inUse (W.pc t i) = true ∨ (within lateL (W.pc t i) = true ∧ o < 37888) := fun h1 h2 h3 h4 => clear_of hil hp h1 h2 h3 h4 ho
  cases w with
  | true =>
    obtain ⟨-, vd, vs, hvd, hvs, h3⟩ := sm_special W.set N hv hl rfl hh hm
    have hdw : dw = .cluster ∧ sw = .sp .global ∧ spanOk (W.pc t i) src sz = true := by
      rcases hb with rfl | ⟨⟨rfl, rfl⟩, hb⟩
      · exfalso
        rcases h3 with ⟨_, _, _, _, p, _, h4⟩ | ⟨_, v, j, _, _, _, h4⟩ <;> exact W.set.global_ne t h4
      · exact ⟨rfl, rfl, hb⟩
    obtain ⟨rfl, rfl, hb'⟩ := hdw
    rcases h3 with ⟨M, ps, h4, h5, p, h6, h7⟩ | ⟨q, v, j, rfl, h4, h5, h6⟩
    · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h7
      obtain ⟨rfl, rfl⟩ := sm_inj h12
      cases sz with
      | bytes x =>
        obtain ⟨j, h13, rfl⟩ := hbyte rfl h4 p h6
        exact use (List.mem_append_right _ (by rw [hl]; exact .head _)) hvd h13 h11
      | tile bs =>
        match bs, hb', h4 with
        | [cs], hb', h4 =>
        simp only [spanOk, Option.any_eq_true, mapv, Option.bind_eq_some_iff] at hb'
        obtain ⟨φ, ⟨tm, h13, h14⟩, h15⟩ := hb'
        have h16 := rd_ok N.win N.lt32 N.on.2 h13
        rw [hvs] at h16
        cases h16
        obtain ⟨h17, h19⟩ := mapT_ok h14 (W.ρ t i)
        rcases h5 with rfl | ⟨-, l, h5⟩
        swap
        · exact (noglobal W.set h17 (by decide) h5).elim
        rw [Env.copies_tile] at h4
        simp only [ite_true] at h4
        replace h4 := bind_iff.1 h4; obtain ⟨cs', -, h4⟩ := h4
        replace h4 := bind_iff.1 h4; obtain ⟨m, h20, h4⟩ := h4
        replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
        replace h4 := bind_iff.1 h4; obtain ⟨_, h21, h4⟩ := h4
        obtain ⟨l0, h21⟩ := Option.isSome_iff_exists.1 (guard_iff.1 h21)
        obtain ⟨h22, h23⟩ := tile_room h4 (al128 W.set h21) p h6
        obtain ⟨h24', h25, h26⟩ := placed_room (tmap_placed W.set h20)
        have T := W.way t
        refine use (c' := c) (n := bif big (W.pc t i) then 16384 else bif Nat.beq (W.pc t i) 1522 then 1024 else 512) (j := p.2 - vd) (List.mem_append_right _ (by rw [hl]; exact .head _)) hvd ?_ ((Nat.add_sub_cancel' h22).trans h11)
        suffices h : m.room ≤ bif big (W.pc t i) then 16384 else bif Nat.beq (W.pc t i) 1522 then 1024 else 512 by omega
        cases hbig : big (W.pc t i) with
        | true => exact h24'
        | false =>
          simp only [hbig, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h15
          have pl : ∀ x, place x = 2 ^ 42 + 2 ^ 18 * (x + 1) := fun _ => rfl
          rcases h15 with ⟨h27, rfl⟩ | ⟨h27, rfl⟩
          · have h29 := T.consts c1423 hil.le (.inl (T.dom dom1423 hil.le (by rw [show (W.st t i).pc = 1522 from h27]; decide) (T.pc_lt hil)))
            rw [h27]
            refine (h25 ?_).le
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
            rw [h19 (by omega)]
            simp only [pl]; omega
          · have h29 := T.consts c1721 hil.le (.inl (T.dom dom1721 hil.le h27 (T.pc_lt hil)))
            have h30 : m.room = 512 := by
              refine h26 ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
            rw [h30]; cases Nat.beq (W.pc t i) 1522 <;> decide
      | im2col _ _ => cases hb'
    · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h6
      obtain ⟨rfl, rfl⟩ := sm_inj h12
      exact use (n := 8) (List.mem_append_right _ (by rw [hl]; cases sz <;> exact .tail _ (.head _))) h4 h5 h11
  | false =>
    rcases hh with ⟨st, h1, b, h2, -, -⟩ | ⟨un, h1, b, h2, rfl, h3⟩
    · exfalso
      obtain ⟨told, pick, hs⟩ := N.step_of hl hv
      obtain ⟨rest, h3, h4⟩ := (cpBulk_own hs).1
      rw [h3] at h1
      rcases List.mem_cons.1 h1 with rfl | h1
      · obtain ⟨_, -, h5⟩ := List.mem_map.1 h2; cases h5
      · rw [h4 _ h1] at h2; simp at h2
    · have hbw : b.op.writes = false := by simpa using h3
      obtain ⟨vd, vs, M, ps, hvd, hvs, h4, h5, p, h6, a, h7, h8⟩ := bulk_rd W.set N hv hl h1 h2 hbw hm
      rcases hb with rfl | ⟨⟨rfl, rfl⟩, -⟩
      swap
      · exact (W.set.global_ne t h8).elim
      have h9 := List.all_eq_true.1 cp_tiles _ (List.mem_range.2 hlen)
      rw [hl] at h9
      by_cases hsw : sw = .sp .global
      · subst hsw; exact (W.set.global_ne t h8).elim
      cases sz with
      | bytes x =>
        obtain ⟨j, h13, rfl⟩ := hbyte rfl h4 p h6
        cases h7
        have hw' : sw = .sp .shared := by
          rcases sw with _ | sp | _
          · simp at h9
          · cases sp <;> first | rfl | (exact absurd rfl hsw) | (simp at h9)
          · simp at h9
        subst hw'
        obtain ⟨o', h10, h11, h12⟩ := W.set.own_inv t h8
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        exact use (n := bulkSz (W.pc t i)) (List.mem_append_right _ (by rw [hl]; exact .head _)) hvs h13 h11
      | _ =>
        left
        rcases sw with _ | sp | _
        · simp at h9
        · cases sp <;> first | exact h9 | (exact absurd rfl hsw) | (simp at h9)
        · simp at h9
end Lachesis.MegaMoe.Epi
