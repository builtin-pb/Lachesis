import Kernels.MegaMoe.LoadH
import Kernels.MegaMoe.OwnRec

/-! # What a loader's copy writes -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The copies' places name the stage of the step. -/
def dstOk (x : Nat × Nat) : Bool := Nat.ble 24 x.1 && match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) dst _ (.tile [_]) (some _) none false) => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt x.1).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match rd (bankAt x.1) dst, termAt (lapOf w r).T x.1 with
    | some T, some F => eqOk x.1 r T (addT (addT (.var 4) (.lit (1024 + stOff x.2 0))) (mulT (remT (addT F (.lit 4)) 5) (stLen x.2)))
    | _, _ => false)
  | _ => false
/-- The copies into the stages, by kind. -/
def putCp : List (Nat × Nat) := [(1518, 3), (1522, 4), (1777, 5), (1817, 5), (1857, 5), (1897, 5), (1782, 6), (1822, 6), (1862, 6), (1902, 6)]
theorem dsts_ok : (putCp.all dstOk) = true := by decide +kernel
theorem puts_full : ∀ x ∈ putCp, x ∈ fullL ∧ 3 ≤ x.2 ∧ x.2 ≤ 6 := by decide

theorem stage_num {B s q : Nat} (hr : B < 2 ^ 25) (hs : q ≤ 1048576) (h : s ≤ 5 * 16384) : (B + (1024 + q)) % 2 ^ 32 = B + (1024 + q) ∧ ((B + (1024 + q)) % 2 ^ 32 + s % 2 ^ 32) % 2 ^ 32 % 2 ^ 32 = B + 1024 + (q + s) := by omega

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem stOff_eq {j : Nat} (h : 3 ≤ j ∧ j ≤ 6) (s : Nat) : stOff j s = stOff j 0 + stLen j * s ∧ stOff j 0 + 5 * stLen j ≤ 204288 ∧ 37888 ≤ stOff j 0 ∧ 512 ≤ stLen j ∧ stLen j ≤ 16384 ∧ stOff j s % 128 = stLen j * s % 128 ∧ stLen j % 128 = 0 := by
  obtain ⟨h1, h2⟩ := h
  interval_cases j <;> refine ⟨?_, by decide, by decide, by decide, by decide, ?_, by decide⟩ <;> simp only [stOff, stLen, Nat.beq, Bool.cond_true, Bool.cond_false] <;> omega

/-- How many bytes a copy of a kind brings, in step `g` of block `c`. -/
noncomputable def World.bytesOf (W : World k d C) (c g j : Nat) : Nat := if j = 3 then tileB W c (g / 16) else stLen j
theorem World.bytes_upd (W : World k d C) {c g j : Nat} (h : 3 ≤ j ∧ j ≤ 6) : updOf W c g j = .mb 0 (-(W.bytesOf c g j : Int)) ∧ 0 < W.bytesOf c g j ∧ W.bytesOf c g j ≤ stLen j ∧ W.bytesOf c g j % 128 = 0 := by
  obtain ⟨h1, h2⟩ := h
  have ht := tileB_in W c (g / 16)
  have ht' : tileB W c (g / 16) % 128 = 0 := by unfold tileB; omega
  interval_cases j
  · exact ⟨rfl, ht.1, ht.2, ht'⟩
  · exact ⟨rfl, show 0 < stLen 4 by decide, show stLen 4 ≤ stLen 4 by decide, show stLen 4 % 128 = 0 by decide⟩
  · exact ⟨rfl, show 0 < stLen 5 by decide, show stLen 5 ≤ stLen 5 by decide, show stLen 5 % 128 = 0 by decide⟩
  · exact ⟨rfl, show 0 < stLen 6 by decide, show stLen 6 ≤ stLen 6 by decide, show stLen 6 % 128 = 0 by decide⟩

namespace World
/-- **Where a copy into a stage writes**: from the beginning of its kind's place in the step's stage. -/
theorem put_place {t : Thread k} {i j g : Nat} (hx : (W.pc t i, j) ∈ putCp) (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : stp W t i = g + 1) :
    ∃ dst src bs mb0, line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.tile [bs]) (some mb0) none false) ∧ (W.st t i).val (env k d t) dst = some (adr t.1 (stOff j (g % 5))) := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have hj : 3 ≤ j ∧ j ≤ 6 := (puts_full _ hx).2
  obtain ⟨e1, e2, -, -, e5, -, -⟩ := stOff_eq hj (g % 5)
  have hok := List.all_eq_true.1 dsts_ok _ hx
  unfold dstOk at hok
  simp only at hok
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  split at hok
  swap
  · cases hok
  rename_i dst src bs mb0 hln
  have hln' : line (W.st t i).pc = _ := hln
  have hok := List.all_eq_true.1 (List.all_eq_true.1 hok (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h24, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨hw, hok⟩ := hok
  split at hok
  swap
  · cases hok
  rename_i T F hT hF
  have hl := laps hw hi hp hF
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := (fit hi.le hp h24).1.base 4 rfl
  have hdst : (W.st t i).val (env k d t) dst = some (adr t.1 (stOff j (g % 5))) := by
    rw [rd_ok N0.win N0.lt32 N0.on.2 hT, eq_at hi hp h24 hok]
    have hrk := rk_lt t
    have h9 : (stp W t i % 10 + 4) % 2 ^ 32 % 2 ^ 32 % 5 = g % 5 := by omega
    have h10 : g % 5 * stLen j ≤ 5 * 16384 := Nat.mul_le_mul (Nat.mod_lt _ (by decide)).le e5
    simp only [addT, mulT, remT, Term.eval, op_add, op_mul, op_rem _ 5 (by decide), hl, h4, h9]
    rw [(stage_num (by omega) (by omega) h10).2, adr_def, e1, Nat.mul_comm (stLen j)]
  exact ⟨_, _, _, _, hln, hdst⟩

/-- **The record of a copy into a stage**, in step `g`: it reads the device's memory, writes the stage's bytes, as many as the kind has, copied or cleared, and signals them. -/
theorem put_rec {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j g : Nat} (hx : (W.pc t i, j) ∈ putCp) (hi : i < (W.runs t).length) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) (hg : stp W t i = g + 1) :
    ∃ (ls ld lf : List Loc) (u0 u1 : Val), (W.runs t)[i] = ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩, .signal (mb t.1 (205664 + 8 * (g % 5))) (.mb 0 (-(W.bytesOf t.1 g j : Int))) u1] ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩])]⟩ ∧
      (∀ l ∈ ls, ∃ v, k.allocLoc 1 v = some l) ∧ (∀ l, l ∈ ld ∨ l ∈ lf ↔ ∃ o, l = sm t.1 o ∧ stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j) ∧ ∀ l ∈ ld, l ∉ lf := by
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  have hj : 3 ≤ j ∧ j ≤ 6 := (puts_full _ hx).2
  have hfull : (W.pc t i, j) ∈ fullL := (puts_full _ hx).1
  obtain ⟨hu, hb0, hb1, hb2⟩ := W.bytes_upd (c := t.1) (g := g) hj
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := stOff_eq hj (g % 5)
  have hg5 : g % 5 < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨dst, src, bs, mb0, hln, hdst⟩ := put_place hx hi hp hg
  have hln' : line (W.st t i).pc = _ := hln
  -- the record, twice
  have hn := (told' TN hi hp).named
  have hmap : ∀ v, (W.st t i).val (env k d t) (if (Win.sp .global) = .sp .global then src else dst) = some v → ((env k d t).tmap v).isSome := fun v hv' => by
    have := tile_map hi hn hln
    unfold TState.num at this
    rwa [hv'] at this
  obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, k1, k2, -, k4, k5, k6, k7, k8, k9⟩ := N0.rec_bulk hln' hv (.inr hmap)
  rw [hdst] at k1; cases k1
  obtain ⟨u, hsg⟩ : ∃ u, sg = some (.signal (mb t.1 (205664 + 8 * (g % 5))) (updOf W t.1 g j) u) := by
    rcases full_rec TN hfull hi hp rfl hg hr hv with ⟨_, _, ⟨h, -⟩, -⟩ | ⟨-, a1, a2, rest, u, h, -, -, h2, -⟩
    · omega
    · rw [k9] at h
      have h := (StepOut.mk.inj h).2
      simp only [List.cons.injEq, and_true, List.cons_append, List.nil_append] at h
      obtain ⟨-, -, h⟩ := h
      cases sg with
      | some x => simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at h; exact ⟨u, by rw [h.1]⟩
      | none =>
        exfalso
        simp only [Option.toList_none, List.nil_append] at h
        split at h
        · cases h
        · simp [Access.signal] at h
  have hvm : vm.isSome = true := by
    rw [hsg] at k8
    cases vm with
    | none => cases k8
    | some _ => rfl
  have hlen : ps.length = W.bytesOf t.1 g j := by
    rw [hsg] at k8
    cases vm with
    | none => cases k8
    | some m =>
      simp only [Option.mapM_some, Option.bind_eq_bind] at k8
      obtain ⟨l1, h12, h13⟩ := Option.map_eq_some_iff.1 k8
      obtain ⟨l2, -, rfl⟩ := Option.map_eq_some_iff.1 h12
      simp only [Option.some.injEq, Access.signal, Access.mk.injEq, Op.rmw.injEq, Upd.mb.injEq, hu, true_and] at h13
      have := h13.2.1
      omega
  -- its bytes
  rw [Env.copies_tile] at k4
  obtain ⟨cs', -, k4⟩ := bind_iff.1 k4
  obtain ⟨m, hm, k4⟩ := bind_iff.1 k4
  obtain ⟨_, -, k4⟩ := bind_iff.1 k4
  rw [ite_eq_left rfl] at k4
  obtain ⟨_, -, k4⟩ := bind_iff.1 k4
  have h128 : adr t.1 (stOff j (g % 5)) % 128 = 0 := by
    have : stLen j * (g % 5) % 128 = 0 := by rw [Nat.mul_mod, e7, Nat.zero_mul, Nat.zero_mod]
    rw [adr_def]; omega
  obtain ⟨f1, f2⟩ := tile_fills (tights _ _ _ (tmap_placed W.set hm)) k4 h128 (by rw [hlen]; exact hb2)
  have hsm : smBytes = 205940 := rfl
  have htop : stOff j (g % 5) + W.bytesOf t.1 g j ≤ smBytes := by
    have := Nat.mul_le_mul_left (stLen j) (show g % 5 + 1 ≤ 5 by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 5] at this; omega
  have loc : ∀ o, stOff j (g % 5) ≤ o → o < stOff j (g % 5) + W.bytesOf t.1 g j → (env k d t).locate .cluster 1 (adr t.1 o) = some (sm t.1 o) := fun o _ h2 => W.set.both t (by unfold ld; omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)
  have at_ : ∀ p ∈ ps, ∀ l, (env k d t).locate .cluster 1 p.2 = some l → ∃ o, l = sm t.1 o ∧ p.2 = adr t.1 o ∧ stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j := fun p hp0 l h => by
    have h1 := f1 p hp0
    rw [hlen] at h1
    obtain ⟨o, ho⟩ : ∃ o, p.2 = adr t.1 o ∧ stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j := by
      rw [adr_def] at h1
      exact ⟨stOff j (g % 5) + (p.2 - adr t.1 (stOff j (g % 5))), by rw [adr_def, adr_def]; omega, by omega, by rw [adr_def]; omega⟩
    rw [ho.1, loc o ho.2.1 ho.2.2] at h
    exact ⟨o, (Option.some.inj h).symm, ho⟩
  refine ⟨ls, ld', lf, u0, u, by rw [k9, hsg, hu, hvm]; rfl, ?_, fun l => ⟨fun h => ?_, ?_⟩, fun l h1 h2 => ?_⟩
  · intro l hl
    obtain ⟨x, -, h⟩ := mapM_mem k5 l hl
    exact ⟨x, (locGl W.set).1 h⟩
  · obtain ⟨p, hp0, h⟩ : ∃ p ∈ ps, (env k d t).locate .cluster 1 p.2 = some l := by
      rcases h with h | h
      · obtain ⟨p, h1, h2⟩ := mapM_mem k6 l h; exact ⟨p, (List.mem_filter.1 h1).1, h2⟩
      · obtain ⟨p, h1, h2⟩ := mapM_mem k7 l h; exact ⟨p, (List.mem_filter.1 h1).1, h2⟩
    obtain ⟨o, h1, -, h2⟩ := at_ p hp0 l h; exact ⟨o, h1, h2⟩
  · rintro ⟨o, rfl, h1, h2⟩
    obtain ⟨p, h3, h4⟩ := f2 (o - stOff j (g % 5)) (by omega)
    have h5 : p.2 = adr t.1 o := by rw [h4, adr_def, adr_def]; omega
    have back : ∀ {ps' : List (Option Nat × Nat)} {ls : List Loc}, ps'.mapM (fun p => (env k d t).locate .cluster 1 p.2) = some ls → p ∈ ps' → sm t.1 o ∈ ls := fun h h' => by
      obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 h'
      have h7 := mapM_getElem h y
      rw [hy, Option.bind_some, h5, loc o h1 h2] at h7
      exact List.mem_of_getElem? h7
    cases hc : p.1.isSome with
    | true => exact .inl (back k6 (List.mem_filter.2 ⟨h3, hc⟩))
    | false => exact .inr (back k7 (List.mem_filter.2 ⟨h3, by simp [hc]⟩))
  · -- no place comes twice
    have nd : (ps.map (·.2)).Nodup := by
      have n1 : ((List.range ps.length).map (adr t.1 (stOff j (g % 5)) + ·)).Nodup := List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
      have n2 : (List.range ps.length).map (adr t.1 (stOff j (g % 5)) + ·) ⊆ ps.map (·.2) := fun x hx => by
        obtain ⟨o, h3, rfl⟩ := List.mem_map.1 hx
        obtain ⟨p, h4, h5⟩ := f2 o (List.mem_range.1 h3)
        exact List.mem_map.2 ⟨p, h4, h5⟩
      exact ((n1.subperm n2).perm_of_length_le (by simp)).nodup_iff.1 n1
    obtain ⟨p, h3, h4⟩ := mapM_mem k6 l h1
    obtain ⟨q, h5, h6⟩ := mapM_mem k7 l h2
    obtain ⟨h3, h7⟩ := List.mem_filter.1 h3
    obtain ⟨h5, h8⟩ := List.mem_filter.1 h5
    obtain ⟨o, h9, h10, -⟩ := at_ p h3 l h4
    obtain ⟨o', h9', h10', -⟩ := at_ q h5 l h6
    obtain ⟨-, rfl⟩ := sm_inj (h9.symm.trans h9')
    obtain rfl := List.inj_on_of_nodup_map nd h3 h5 (h10.trans h10'.symm)
    simp [h7] at h8
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.put_rec
