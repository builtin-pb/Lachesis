import Kernels.MegaMoeEightGpus.Parts
import Kernels.MegaMoeEightGpus.OwnShutDefs
import Kernels.MegaMoeEightGpus.Reach
import Kernels.MegaMoeEightGpus.Reads
import Kernels.MegaMoeEightGpus.OwnTold
import Kernels.MegaMoeEightGpus.GValid

/-! # Who uses a region of shared memory -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem shut_no {lo hi n v j c o : Nat} (h : clearB lo hi n v = true) (hn : n ≤ 16384) (hj : j < n) (he : v + j = adr c o) (h1 : lo ≤ o) (h2 : o < hi) (h3 : o < smBytes) : False := by
  simp only [clearB, outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h
  rw [adr_def] at he
  unfold smBytes at h3
  omega
theorem shut_map {lo hi v p j c o : Nat} (h : clearB lo hi 8 v = true) (h0 : v < 2 ^ 25) (hp : p < 2) (hj : j < 8) (he : p * 2 ^ 24 + v % 2 ^ 24 + j = adr c o) (h1 : lo ≤ o) (h2 : o < hi) (h3 : o < smBytes) : False := by
  simp only [clearB, outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h
  rw [adr_def] at he
  unfold smBytes at h3
  omega

variable {k : Job} {C : Calls} {W : World k C}
namespace World
theorem apartB {t : Thread k} {i n v : Nat} {Z : Nat → Nat → Bool} {a : Src Nat} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : awayB Z (W.pc t i) a n = true) (hv : (W.st t i).val (env k t) a = some v) : Z n v = true := by
  have N := W.nx (List.getElem?_eq_getElem hi')
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 hc
  obtain ⟨σ, h3, -⟩ := tried hi' hp h h2
  have h4 := rd_ok N.win N.lt32 N.on.2 h1
  rw [hv] at h4
  rw [Option.some.inj h4]; exact h3

/-- Only the last warps come to the lines behind 3353 where its place is held. -/
theorem late_roles : ((List.range 3149).all fun j => !within [(3354, 5767), (6492, 6502)] (3354 + j) || Nat.beq (roleAt (3354 + j) % 2 ^ 16) 0) = true := by decide +kernel
/-- A generic load or store of the text is somewhere in a rank's buffer, so in no shared memory. -/
theorem gen_lines : ((List.range len).all fun p => match (line p).2 with | .ld _ .generic .. => Nat.ble 118 p && Nat.blt p tlen && !byHand.any (Nat.beq p) | .st _ .generic .. => Nat.blt p tlen && !byHand.any (Nat.beq p) | _ => true) = true := by decide +kernel
/-- The text loads by four windows. -/
theorem ld_windows : ((List.range len).all fun p => match (line p).2 with | .ld _ w .. => (match w with | .generic | .sp .shared | .sp .global | .sp .param => true | _ => false) | _ => true) = true := by decide +kernel
theorem gen_away (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < 6503) (hb : byHand.any (Nat.beq (W.pc t i)) = false) {a : Src Nat} {n v j : Nat} (hx : (a, n) ∈ gtaps (line (W.pc t i)).2) (hv : (W.st t i).val (env k t) a = some v) (hj : j < n) {c o : Nat} :
    (env k t).locate .generic 1 (v + j) ≠ some (sm k c o) := fun h => by
  obtain ⟨v', h1, q, hq, h2, h3, -, -⟩ := gaddr hi hp (TN t i hi hp).owed hl hb hx
  rw [hv] at h1; cases h1
  rw [gen_eq W rfl hq (by omega) (by omega)] at h
  obtain ⟨l, h4, h5⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h4
  rw [sm_def] at h5; cases h5

theorem free_taps : (freeL.all fun (p, _, _, x) => (taps (line p).2).all fun y => Nat.beq y.n 8 && decide (y.src = .disp x 32 0)) = true := by decide +kernel
theorem odd_addr {t : Thread k} {i v : Nat} {Z : Nat → Nat → Bool} (hi' : i < (W.runs t).length) (hp : W.Past t i) (hb : oddB Z (W.pc t i) = true) {x : Tp} (hx : x ∈ taps (line (W.pc t i)).2) (hv : (W.st t i).val (env k t) x.src = some v) : Z x.n v = true := by
  have N := W.nx (List.getElem?_eq_getElem hi')
  unfold oddB at hb
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨⟨p, a, b, y⟩, h3, h4⟩ := List.any_eq_true.1 h1
    rw [Nat.beq_eq] at h4
    have h4 : W.pc t i = p := h4
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 free_taps _ h3) x (h4 ▸ hx)
    rw [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h5
    rw [h5.2, free_at hi' hp h4 h3] at hv
    rw [← Option.some.inj hv, h5.1]
    exact List.all_eq_true.1 h2 _ (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  · obtain ⟨tm, h3, h4⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h2 x hx)
    rw [Bool.and_eq_true] at h4
    have hr : 3354 ≤ W.pc t i ∧ W.pc t i < 6502 := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1; omega
    have h5 := held held2835 hi' hp h1
    have hw : 8 ≤ wp t ∧ wp t < 16 := by
      have hr' := role hi' hp (by omega)
      have h6 := List.all_eq_true.1 late_roles (W.pc t i - 3354) (List.mem_range.2 (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1; omega))
      rw [show 3354 + (W.pc t i - 3354) = W.pc t i by omega, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h6
      refine ⟨?_, W.wp_lt t⟩
      by_contra h7
      have h8 := Nat.testBit_mod_two_pow (roleAt (W.pc t i)) 16 (2 * wp t + rk t)
      have := rk_lt t
      rw [h6.resolve_left (by rw [h1]; decide), hr', Nat.zero_testBit, decide_eq_true (by omega)] at h8; cases h8
    have h6 := List.all_eq_true.1 h4.2 (wp t) (by obtain ⟨a, b⟩ := hw; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have h7 := List.all_eq_true.1 (List.all_eq_true.1 h6 (rk t) (List.mem_range.2 (rk_lt t))) (ln t) (List.mem_range.2 (ln_lt t))
    have h8 := rd_ok N.win N.lt32 N.on.2 h3
    rw [hv, only_eval h4.1, h5] at h8
    rw [Option.some.inj h8]; exact h7

/-- The generic loads of the text are in no shared memory. -/
def LoadsAway (W : World k C) : Prop := ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i < 6503 → byHand.any (Nat.beq (W.pc t i)) = false → ∀ {a : Src Nat} {n v j : Nat}, (a, n) ∈ gtaps (line (W.pc t i)).2 → (W.st t i).val (env k t) a = some v → j < n → ∀ {c o : Nat}, (env k t).locate .generic 1 (v + j) ≠ some (sm k c o)
/-- The generic stores of the text are in no shared memory. -/
def StoresAway (W : World k C) : Prop := ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → ∀ {sem : Strength Wr} {n : Nat} {a : Src Nat} {xs : List (Src Nat)}, line (W.pc t i) = (none, .st sem .generic n a xs) → ∀ {v j c o : Nat}, (W.st t i).val (env k t) a = some v → j < n * xs.length → (env k t).locate .generic 1 (v + j) ≠ some (sm k c o)

/-- Who uses a byte of a region of shared memory, where the generic stores, and for a read the generic loads, are elsewhere. -/
theorem shut_core (Gs : StoresAway W) {lo hi : Nat} {Ls : List Nat} (OK : ∀ p < tlen, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true) (h64 : 1536 ≤ lo ∨ 312 ∈ Ls ∧ 460 ∈ Ls) (hsm : hi ≤ smBytes) {e : W.E} (Gl : ¬W.H.Writes e → LoadsAway W) {c o : Nat} (hl : W.H.In e (sm k c o)) (hi0 : ¬W.H.IsInit e) (hw : W.H.IsMemOp e) (h1 : lo ≤ o) (h2 : o < hi) :
    (∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ Ls ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∨ ∃ i0 b, W.H.ev e = .unit i0 b ∧ b.op.writes = false := by
  have ho : o < smBytes := by omega
  have hsm' : smBytes = 229764 := rfl
  by_cases hur : ∃ i0 b, W.H.ev e = .unit i0 b ∧ b.op.writes = false
  · exact .inr hur
  left
  obtain ⟨w, hwr⟩ : ∃ w : Bool, W.H.Writes e ↔ w = true := by
    by_cases h : W.H.Writes e
    · exact ⟨true, by simp [h]⟩
    · exact ⟨false, by simp [h]⟩
  obtain ⟨t, i, rc, fp, hr, hv, hh, hm, hp, hroot⟩ := source (by rw [sm_def] at hl; exact hl) (by intro _ _ h; cases h) hi0 (w := w) hwr hw
  rw [← sm_def] at hm
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  by_cases hLs : W.pc t i ∈ Ls
  · exact ⟨t, i, hil, hp, hLs, hroot⟩
  exfalso
  have hr24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by
    refine in_text hlen hln ?_
    cases hk : special i' with
    | true => exact .inr rfl
    | false => obtain ⟨x, hx, -⟩ := tap_ok W.set N hln hk hh hm; exact .inl ⟨x, hx⟩
  obtain ⟨h24, h65⟩ := id hr24
  have hrole := role hil hp hr24
  obtain ⟨Z, hZ, hT⟩ := (OK _ h65).resolve_left hLs
  unfold shutL at hT
  simp only [Bool.or_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq, or_assoc] at hT
  have spec : ∀ p ∈ [312, 460], W.pc t i = p → special i' = false := fun p h3 h4 => by
    have h5 : (line p).2 = i' := by rw [← h4, hln]
    rw [← h5]
    exact (by decide +kernel : ∀ p ∈ [312, 460], special (line p).2 = false) p h3
  rcases hT with hT | hT | hT | hT | hT | hT
  · cases hT
  · omega
  · rw [hT, Nat.zero_testBit] at hrole; cases hrole
  · rcases h64 with h64 | h64
    · obtain ⟨x, hx, -, v, j, hval, hj, he, -⟩ := tap_ok W.set N hln (spec _ (.head _) hT) hh hm
      obtain ⟨h4, h5, h6⟩ := counting hil hp (.inl hT) (by rw [hln]; exact hx) hval
      rw [adr_def] at he; omega
    · exact hLs (hT ▸ h64.1)
  · rcases h64 with h64 | h64
    · obtain ⟨x, hx, -, v, j, hval, hj, he, -⟩ := tap_ok W.set N hln (spec _ (.tail _ (.head _)) hT) hh hm
      obtain ⟨h4, h5, h6⟩ := counting hil hp (.inr hT) (by rw [hln]; exact hx) hval
      rw [adr_def] at he; omega
    · exact hLs (hT ▸ h64.2)
  unfold shutP at hT
  rw [Bool.and_eq_true, Bool.and_eq_true] at hT
  obtain ⟨⟨hA, hS⟩, hM⟩ := hT
  cases hk : special i' with
  | false =>
    obtain ⟨x, hx, -, v, j, hval, hj, he, -⟩ := tap_ok W.set N hln hk hh hm
    have h4 : clearB lo hi x.n v = true := hZ _ _ <| by
      rw [Bool.or_eq_true] at hA
      rcases hA with hA | hA
      · exact odd_addr hil hp hA (by rw [hln]; exact hx) hval
      · exact apartB hil hp hr24 (List.all_eq_true.1 hA x (by rw [hln]; exact hx)) hval
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 hlen)) x (by rw [hln]; exact hx)
    rw [ble_dec, decide_eq_true_eq] at h5
    exact shut_no h4 h5 hj he h1 h2 ho
  | true =>
    cases w with
    | false =>
      have hnw : ¬W.H.Writes e := by simp [hwr]
      cases hev : W.H.ev e with
      | init l v => exact hi0 ⟨_, _, hev⟩
      | unit i0 b =>
        refine hur ⟨i0, b, hev, ?_⟩
        rcases b with ⟨f, op⟩
        unfold Exec.Writes at hnw
        cases op <;> simp [Exec.acc?, hev, Op.writes] at hnw ⊢
      | own t' r0 j y =>
        obtain ⟨e0, j0, y0, h6, h7 | h7⟩ := hroot
        swap
        · simp [Exec.issueOf, hev] at h7
        subst h7
        rw [hev] at h6
        cases h6
        obtain ⟨i1, n, rc', h3, h4, h5⟩ := own_pos hev
        obtain ⟨-, rfl⟩ := Prod.mk.inj h3
        obtain rfl := Option.some.inj (hr.symm.trans h4)
        cases y with
        | acc b =>
          obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
          have hg := bare N hv hln (List.mem_of_getElem? h8)
          subst hg
          have hbw : b.op.writes = false := by
            rcases b with ⟨f, op⟩
            unfold Exec.Writes at hnw
            cases op <;> simp [Exec.acc?, hev, Op.writes, Op.mapR] at hnw ⊢
          rcases own_reads W.set N hv hln (List.mem_of_getElem? h8) (List.mem_of_getElem? h9) hbw (c := c) (o := o) ((in_own hev).1 hl) with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, w0, _, _, _, rfl⟩ | ⟨a, n1, v, j1, rfl, h10, h11, h12⟩
          · cases hk
          · obtain rfl : w0 = .generic := by
              have := List.all_eq_true.1 ld_windows _ (List.mem_range.2 hlen)
              rw [hln] at this
              rcases w0 with _ | sp | _
              · rfl
              · cases sp <;> first | (cases hk; done) | (cases this)
              · cases hk
            have hg := List.all_eq_true.1 gen_lines _ (List.mem_range.2 hlen)
            rw [hln] at hg
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
            obtain ⟨v, ls, u, pk, g1, g2, rfl, -⟩ := N.rec_ld hln hv
            rcases j with _ | j
            swap
            · simp at h8
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h8
            subst h8
            obtain ⟨⟨l, q⟩, g5, g6⟩ := List.mem_map.1 (List.mem_of_getElem? h9)
            cases g6
            obtain ⟨j1, g7, g8⟩ := mem_elems g2 (List.fst_mem_of_mem_zipIdx g5) ((in_own hev).1 hl)
            exact Gl hnw hil hp h65 hg.2 (by rw [hln, gtaps_ld rfl]; exact .head _) g1 g7 g8
          · obtain ⟨o', -, h13, h14⟩ := W.set.own_inv t h12
            obtain ⟨rfl, rfl⟩ := sm_inj h14
            unfold spots' at hS
            rw [hln] at hS
            exact shut_no (hZ _ _ (apartB hil hp hr24 (List.all_eq_true.1 hS (a, 4) (.head _)) h10)) (show 4 ≤ 16384 by decide) h11 h13 h1 h2 ho
        | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hw
    | true =>
    obtain ⟨rfl, h3⟩ := sm_special W.set N hv hln hk hh hm
    cases i' with
    | cpBulk dw sw dst src sz mb cm g =>
      have hb := List.all_eq_true.1 bulks _ (List.mem_range.2 hlen)
      unfold bulkOk at hb
      rw [hln] at hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ble_dec, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, -⟩, hb⟩ := hb
      obtain ⟨vd, vs, hvd, hvs, h3⟩ := h3
      have hdw : dw = .cluster ∧ sw = .sp .global ∧ spanOk (W.pc t i) src sz = true := by
        rcases hb with rfl | ⟨⟨rfl, rfl⟩, hb⟩
        · exfalso
          rcases h3 with ⟨_, _, _, _, p, _, h4⟩ | ⟨_, v, j, _, _, _, h4⟩ <;> exact W.set.global_ne t h4
        · exact ⟨rfl, rfl, hb⟩
      obtain ⟨rfl, rfl, hb'⟩ := hdw
      rcases h3 with ⟨M, ps, h4, h5, p, h6, h7⟩ | ⟨q, v, j, rfl, h4, h5, h6⟩
      · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h7
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        have key : ∀ n, (dst, n) ∈ spots' (W.pc t i) → n ≤ 16384 → vd ≤ p.2 → p.2 < vd + n → False := fun n h13 h14 h15 h16 => by
          have h17 := List.all_eq_true.1 hS _ h13
          exact shut_no (hZ _ _ (apartB hil hp hr24 h17 hvd)) h14 (show p.2 - vd < n by omega) (by omega : vd + (p.2 - vd) = adr c o) h1 h2 ho
        cases sz with
        | bytes x =>
          simp only [spanOk, Option.any_eq_true] at hb'
          obtain ⟨tm, h13, h14⟩ := hb'
          obtain ⟨σ, h15, -⟩ := tried hil hp hr24 h14
          rw [ble_dec, decide_eq_true_eq] at h15
          unfold Env.copies at h4
          replace h4 := bind_iff.1 h4
          obtain ⟨kv, h16, h4⟩ := h4
          rw [rd_ok N.win N.lt32 N.on.2 h13] at h16
          cases h16
          replace h4 := bind_iff.1 h4
          obtain ⟨_, -, h4⟩ := h4
          cases h4
          obtain ⟨j, h17, rfl⟩ := List.mem_map.1 h6
          rw [List.mem_range] at h17
          exact key 7168 (by unfold spots'; rw [hln]; exact .head _) (by decide) (Nat.le_add_right _ _) (by simp only; omega)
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
          · exact noglobal W.set h17 (by decide) h5
          rw [Env.copies_tile] at h4
          simp only [ite_true] at h4
          replace h4 := bind_iff.1 h4
          obtain ⟨cs', -, h4⟩ := h4
          replace h4 := bind_iff.1 h4
          obtain ⟨m, h20, h4⟩ := h4
          replace h4 := bind_iff.1 h4
          obtain ⟨_, -, h4⟩ := h4
          replace h4 := bind_iff.1 h4
          obtain ⟨_, h21, h4⟩ := h4
          obtain ⟨l0, h21⟩ := Option.isSome_iff_exists.1 (guard_iff.1 h21)
          obtain ⟨h22, h23⟩ := tile_room h4 (al128 W.set h21) p h6
          obtain ⟨h24', h25, h26⟩ := placed_room (tmap_placed W.set h20)
          have T := W.way t
          refine key (bif big (W.pc t i) then 16384 else 1024) (by unfold spots'; rw [hln]; exact .head _) (by cases big (W.pc t i) <;> decide) h22 (h23.trans_le (Nat.add_le_add_left ?_ _))
          cases hbig : big (W.pc t i) with
          | true => exact h24'
          | false =>
            simp only [hbig, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h15
            have pl : ∀ x, Lachesis.MegaMoeEightGpus.place x = 2 ^ 42 + 2 ^ 18 * (x + 1) := fun _ => rfl
            rcases h15 with ⟨h27, rfl⟩ | ⟨h27, rfl⟩
            · have h29 := T.consts c1423 hil.le (.inl (T.dom dom1423 hil.le (by rw [show (W.st t i).pc = 1417 from h27]; decide) h65))
              refine (h25 ?_).le
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
            · have h29 := T.consts c1721 hil.le (.inl (T.dom dom1721 hil.le h27 h65))
              refine (h26 ?_).le.trans (by decide)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h29
              rw [h19 (by omega)]
              simp only [pl]; omega
        | im2col _ _ => cases hb'
      · obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h6
        obtain ⟨rfl, rfl⟩ := sm_inj h12
        rw [hln] at hM
        simp only [Bool.or_eq_true, decide_eq_true_eq, Option.all_some] at hM
        exact shut_no (hZ _ _ (apartB hil hp hr24 (hM.resolve_left (by decide)) h4)) (by decide) h5 h11 h1 h2 ho
    | commit a m =>
      obtain ⟨q, vm, v, p, j, rfl, h4, h5, h6, h7, v', h8, h9⟩ := h3
      obtain ⟨c', o', h10, h11, h12, h13, h14⟩ := W.set.both_inv t h9
      obtain ⟨rfl, rfl⟩ := sm_inj h14
      rw [hln] at hM
      obtain ⟨tm, h15, h16⟩ := (Option.any_eq_true _ _).1 hM
      obtain ⟨σ, h17, -⟩ := tried hil hp hr24 h16
      have h18 := rd_ok N.win N.lt32 N.on.2 h15
      rw [h5] at h18
      rw [← Option.some.inj h18, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h17
      have h19 : p < 2 := by by_contra h; rw [W.set.mapa_none t (by omega)] at h8; cases h8
      rw [W.set.hmap t _ _ h17.1 h19] at h8
      cases h8
      exact shut_map (hZ _ _ h17.2) h17.1 h19 h7 h13 h1 h2 ho
    | st sm' sp n a xs =>
      obtain ⟨rfl, v, j, h4, h5, h6⟩ := h3
      exact Gs hil hp hln h4 h5 h6
    | alloc a n =>
      obtain ⟨v, j, h4, h5, h6⟩ := h3
      obtain ⟨o', h7, h8, h9⟩ := W.set.own_inv t h6
      obtain ⟨rfl, rfl⟩ := sm_inj h9
      unfold spots' at hS
      rw [hln] at hS
      exact shut_no (hZ _ _ (apartB hil hp hr24 (List.all_eq_true.1 hS (a, 4) (.head _)) h4)) (show 4 ≤ 16384 by decide) h5 h8 h1 h2 ho
    | stmatrix n tr a xs =>
      obtain ⟨told, mm, q, hq, f, off, ⟨v, pick, rest, so, ok, h4, h5⟩, h6, ⟨y, h7, h8⟩, h9, h10, j, h11, h12⟩ := h3
      have hb := List.all_eq_true.1 stm_lines _ (List.mem_range.2 hlen)
      rw [hln] at hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨rfl, hn⟩, hx⟩, -⟩, -⟩, h28⟩, -⟩ := hb
      obtain ⟨o', h13, h14, h15⟩ := W.set.own_inv t h12
      obtain ⟨rfl, rfl⟩ := sm_inj h15
      -- the event's stage
      obtain ⟨k', x, he, hk'⟩ : ∃ k' x, W.H.ev e = .own t (t, i) k' x ∧ 2 ≤ k' ∧ x ≠ .fail := by
        obtain ⟨e0, j0, y0, h16, rfl | h17⟩ := hroot
        · obtain ⟨i', n, rc', h18, h19, h20⟩ := own_pos h16
          cases h18
          obtain rfl := Option.some.inj (hr.symm.trans h19)
          cases y0 with
          | acc b =>
            refine ⟨j0, _, h16, (meet_stages h5 h20).elim (fun h21 => ?_) (·.1), by simp⟩
            rw [in_own h16] at hl
            rw [show (Ev.acc b).fp = _ from h21, List.mem_singleton] at hl
            exact absurd hl.symm (ns_far.1 _ _ _ _ _)
          | _ =>
            exfalso
            unfold Exec.IsMemOp Exec.Writes Exec.Reads at hw; rw [h16] at hw
            simp [Exec.acc?, h16] at hw
        · exfalso
          obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
            unfold Exec.issueOf at h17; split at h17
            · rename_i b hb; cases h17; exact ⟨b, hb⟩
            · cases h17
          obtain ⟨t', n, u, j', rc', b0, x, h18, h19, h20, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, h16⟩)
          rw [h16] at h20
          cases h20
          obtain rfl := Option.some.inj (hr.symm.trans h18)
          have : rc.unit = [] := by
            exact meet_unit h5
          rw [this] at h19; simp at h19
      obtain ⟨u, i', h16, h17, h18, h19, h20, h21, h22⟩ := stm_offer hr hln h5 he hk'.1 hk'.2 h9 h10
      have hoff : off + j < 16 := by
        have h23 := congrArg Prod.snd h8
        simp only [matrixCoord, ite_true] at h23
        have := (env k t).lane.isLt
        rcases hn with rfl | rfl <;> omega
      have hrk : rk u = rk t := by unfold rk; rw [h16]
      have out : clearB lo hi 16 f.arg = true := hZ _ _ <| by
        rw [hln] at hM
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hM
        rcases hM with hb | ⟨h23, h24'⟩
        · rw [← h21] at hb; exact apartB h19 h20 (by omega) hb h22
        · rw [Option.any_eq_true] at h24'
          obtain ⟨tm, h25, h26⟩ := h24'
          rw [Bool.and_eq_true] at h26
          have N' := W.nx (List.getElem?_eq_getElem h19)
          rw [← h21] at h25 h23
          have h27 := rd_ok N'.win N'.lt32 N'.on.2 h25
          rw [h22, only_eval h26.1, held held2818 h19 h20 h23] at h27
          obtain ⟨σ, h29, -⟩ := tried h19 h20 (by omega) (by rw [h21]; exact h28)
          rw [decide_eq_true_eq] at h29
          have h30 := W.wp_lt u
          have h31 : wp u ∈ [8, 9, 10, 11, 12, 13, 14, 15] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          rw [Option.some.inj h27]
          exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h26.2 _ h31) _ (List.mem_range.2 (rk_lt u))) _ (List.mem_range.2 (ln_lt u))
      exact shut_no out (by decide) hoff (by rw [← Nat.add_assoc]; exact h14) h1 h2 ho
    | _ => exact h3.elim

/-- **Who uses a byte of a region of shared memory** that the tables shut to all lines but `Ls`: one of these, or a unit that only reads. The region lies behind the experts' counters, or the lines that count are of `Ls`. -/
theorem shut_ (TN : ToldAll W) {lo hi : Nat} {Ls : List Nat} (OK : ∀ p < tlen, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true) (h64 : 1536 ≤ lo ∨ 312 ∈ Ls ∧ 460 ∈ Ls) (hsm : hi ≤ smBytes) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi0 : ¬W.H.IsInit e) (hw : W.H.IsMemOp e) (h1 : lo ≤ o) (h2 : o < hi) :
    (∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ Ls ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∨ ∃ i0 b, W.H.ev e = .unit i0 b ∧ b.op.writes = false := 
  shut_core (fun {t i} hi hp {sem n a xs} hln {v j c o} hv hj => by
    have hlen : W.pc t i < len := (W.nx (List.getElem?_eq_getElem hi)).lt
    have hg := List.all_eq_true.1 gen_lines _ (List.mem_range.2 hlen)
    rw [hln] at hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', blt_dec, decide_eq_true_eq] at hg
    exact gen_away TN hi hp hg.1 hg.2 (by rw [hln, gtaps_st rfl]; exact .head _) hv hj) OK h64 hsm (fun _ {_ _} hi hp h65 hb {_ _ _ _} hx hv hj {_ _} => gen_away TN hi hp h65 hb hx hv hj) hl hi0 hw h1 h2

/-- **Who uses a byte of a region behind the experts' counters**: a line of `Ls`, or a unit that only reads. -/
theorem shut (TN : ToldAll W) {lo hi : Nat} {Ls : List Nat} (OK : ∀ p < tlen, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true) (h64 : 1536 ≤ lo) (hsm : hi ≤ smBytes) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi0 : ¬W.H.IsInit e) (hw : W.H.IsMemOp e) (h1 : lo ≤ o) (h2 : o < hi) :
    (∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ Ls ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∨ ∃ i0 b, W.H.ev e = .unit i0 b ∧ b.op.writes = false := shut_ TN OK (.inl h64) hsm hl hi0 hw h1 h2

/-- **Who writes a byte of a region of shared memory**: a line of `Ls`; it needs only that the generic stores are elsewhere. -/
theorem shut_write (Gs : StoresAway W) {lo hi : Nat} {Ls : List Nat} (OK : ∀ p < tlen, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true) (h64 : 1536 ≤ lo ∨ 312 ∈ Ls ∧ 460 ∈ Ls) (hsm : hi ≤ smBytes) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi0 : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : lo ≤ o) (h2 : o < hi) :
    ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ W.pc t i ∈ Ls ∧ W.Of e t i := by
  rcases shut_core Gs OK h64 hsm (fun h => (h hw).elim) hl hi0 (.inr hw) h1 h2 with ⟨t, i, g1, g2, g3, e0, j, y, g4, g5⟩ | ⟨i0, b, g1, g2⟩
  · exact ⟨t, i, g1, g2, g3, e0, j, y, g4, g5.imp_left .symm⟩
  · exfalso
    rcases b with ⟨f, op⟩
    unfold Exec.Writes at hw
    cases op <;> simp [Exec.acc?, g1, Op.writes] at hw g2
end World
end Lachesis.MegaMoeEightGpus
