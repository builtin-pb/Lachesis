import Kernels.MegaMhc.Loads
import Kernels.MegaMhc.Numbers

/-! # The sums that warps 3 and 12 to 15 load

`Ways.puts`: what a lane stores in its block's array. `Ways.sum_loaded`: a lane that adds the workers' sums loads what Post's lane stored of the split. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The record of a plain store of four bytes, with its number. -/
theorem stored_num {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {w L d B : Nat} (n : Nums k t ρ w L d B) {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc} (A : At (env k t) s i (as.map (Term.eval ρ)) r s') (hi : plainly i = true) (hs : stores i = true) {st : Bool} {o : Nat} {r0 : Rel} (hp : place i as = some (.sm st 4 o r0)) (h4 : (o + r0.at w L) % 4 = 0) :
    r = ⟨[[.acc ⟨smw k t.1 (o + r0.at w L) 4, .write .weak ((as.getD 1 (.lit 0)).eval ρ % 2 ^ (8 * 4))⟩]], []⟩ := by
  unfold plainly at hi
  split at hi
  · cases hs
  · next w' a x =>
    unfold place at hp
    rw [ite_eq_right (by simp [still])] at hp
    simp only [simple, List.length_singleton, Nat.mul_one] at hp
    obtain ⟨⟨o', r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
    dsimp only at h2
    split at h2 <;> cases h2
    next hs' =>
    obtain ⟨e, e'⟩ := shAt_eval h1 n.lane.1 n.warp.1 n.lane.2 n.warp.2 hs'.2
    have hl := vals_length A.args
    obtain ⟨a0, a1, rfl⟩ := List.length_eq_two.1 (by simpa [Instr.srcs] using hl : as.length = 2)
    simp only [List.map_cons, List.map_nil] at A
    rw [show a0.eval ρ = _ from e] at A
    exact At.st_shared h A (by simp only [List.length_singleton]; omega) (by simp) (by simpa using h4) (by norm_num)
  · cases hi

/-- The `n`-th store of a leg is a word at `o` and what `r` says of the thread. -/
noncomputable def Log.storesAt (P : Log) (n o : Nat) (r : Rel) : Bool := match P.nth (fun | .st .. => true | _ => false) n with
  | some it => it.on.isNone && (match it.place with | some (.sm true 4 o' r') => Nat.beq o' o && decide (r' = r) | _ => false) && plainly (lines it.pc).2 && stores (lines it.pc).2
  | none => false
theorem Log.stores_item {P : Log} {n o : Nat} {r : Rel} (h : P.storesAt n o r = true) :
    ∃ it ∈ P.items, it.on = none ∧ it.place = some (.sm true 4 o r) ∧ plainly (lines it.pc).2 = true ∧ stores (lines it.pc).2 = true ∧ P.put n 1 = it.args.getD 1 (.lit 0) := by
  unfold storesAt at h
  split at h
  · next it hn =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨it, List.mem_of_mem_filter (List.mem_of_getElem? hn), h1, ?_, h3, h4, congrArg (fun z : Option Item => z.elim (Term.lit 0) fun it => it.args.getD 1 (.lit 0)) hn⟩
    split at h2
    · next h5 =>
      simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2; exact h5
    · cases h2
  · cases h

/-- The step at line `pc` loads a word from `o` and what `r` says of the thread. -/
noncomputable def Log.loadsOn (P : Log) (pc o : Nat) (r : Rel) : Bool := match P.step pc 0 with
  | some it => it.on.isNone && (match it.place with | some (.sm false 4 o' r') => Nat.beq o' o && decide (r' = r) | _ => false) &&
      (match (lines it.pc).2 with | .ld .weak (.sp .shared) w' ds _ => Nat.beq w' 4 && Nat.beq ds.length 1 | _ => false)
  | none => false
theorem Log.loads_on {P : Log} {pc o : Nat} {r : Rel} (h : P.loadsOn pc o r = true) :
    ∃ it ∈ P.items, it.on = none ∧ it.place = some (.sm false 4 o r) ∧ (∃ ds a, (lines it.pc).2 = .ld .weak (.sp .shared) 4 ds a ∧ ds.length = 1) ∧ P.at pc 0 0 = told it.o 0 := by
  unfold loadsOn at h
  split at h
  · next it hn =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨it, (P.step_mem hn).1, h1, ?_, ?_, by unfold Log.at; rw [hn]; rfl⟩
    · split at h2
      · next h4 =>
        simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h2
        obtain ⟨rfl, rfl⟩ := h2; exact h4
      · cases h2
    · split at h3
      · next h4 =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at h3
        obtain ⟨rfl, h5⟩ := h3; exact ⟨_, _, h4, h5⟩
      · cases h3
  · cases h

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {u v : Threads S} {j j' : Nat} {x y : Tag × Spot} {it : Item} {a : X.E}

/-- **What a lane stores is there, by its bytes.** -/
theorem puts {o : Nat} {r : Rel} (U : W.Use a v j y it (.sm true 4 o r) true) (h88 : o ≠ 226588) (hp : plainly (lines it.pc).2 = true ∧ stores (lines it.pc).2 = true) (h4 : (o + r.at (W.who v).w (W.who v).l) % 4 = 0) :
    (∃ n, X.H.wv a = .num n) ∧ ∀ q < 4, X.H.Puts a (sm ⟨S, v.1⟩ v.2.1 (o + r.at (W.who v).w (W.who v).l + q)) ((it.args.getD 1 (.lit 0)).eval (W.val v j) / 256 ^ q % 256) := by
  obtain ⟨k, fp, op, he, -⟩ := U.own (by decide) h88 (.inr (U.writes.1 rfl))
  obtain ⟨rc, m, hr, hz⟩ := Run.own_pos he
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have ho : it.on = none := by
    have hp := U.place
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have hp' : MegaMhc.place (lines it.pc).2 it.args = some (.sm true 4 o r) := by have := U.place; unfold Item.place at this; simpa [ho] using this
  have A := ((W.leg v U.tag (m := it.o) (by omega) (W.paid v _ hi.le (Run.here he))).item it U.item le_rfl hi).at_ (W.coded v) ((W.tape v).next hr) ho
  rw [W.isW v, W.isL v] at h4 ⊢
  have e := stored_num (X.setup v.1) (W.nums U.tag U.who) A hp.1 hp.2 hp' h4
  subst e
  have hz : (Ev.acc ⟨fp, op⟩ : Ev Loc) = .acc ⟨smw ⟨S, v.1⟩ v.2.1 (o + r.at (v.2.2 / 32) (v.2.2 % 32)) 4, .write .weak ((it.args.getD 1 (.lit 0)).eval (W.val v j) % 2 ^ (8 * 4))⟩ := by
    obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    have h1 := List.mem_of_getElem? h1
    rw [List.mem_singleton] at h1; subst h1
    have h2 := List.mem_of_getElem? h2
    exact List.mem_singleton.1 h2
  injection hz with hz
  injection hz with h1 h2
  subst h1 h2
  have wv_ : X.H.wv a = .num ((it.args.getD 1 (.lit 0)).eval (W.val v j) % 2 ^ (8 * 4)) := by simp [Exec.wv, he, Exec.acc?]
  refine ⟨⟨_, wv_⟩, fun q hq i hi => ?_⟩
  rw [Exec.fp_own he] at hi
  simp only [Ev.fp, smw, List.map_map, List.getElem?_map] at hi
  obtain ⟨i', h5, h6⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨h7, rfl⟩ := List.getElem?_eq_some_iff.1 h5
  rw [List.getElem_range] at h6
  have h6 := (byte_sm (k := ⟨S, v.1⟩) _ _).symm.trans h6
  simp [sm] at h6
  subst h6
  rw [wv_]
  simp only [Val.part, Option.some.injEq]
  rw [bits_byte, show 2 ^ (8 * 4) = 256 ^ 4 by norm_num]
  have := part_byte (z := (it.args.getD 1 (.lit 0)).eval (W.val v j)) (a := 0) hq
  simpa using this

theorem same_thread (h1 : v.1 = u.1) (hb : (W.who v).b = (W.who u).b) (hw : (W.who v).w = (W.who u).w) (hl : (W.who v).l = (W.who u).l) : v = u := by
  rw [W.isB, W.isB] at hb; rw [W.isW, W.isW] at hw; rw [W.isL, W.isL] at hl
  obtain ⟨κ, c, t⟩ := v; obtain ⟨κ', c', t'⟩ := u
  dsimp only at h1; subst h1
  obtain rfl : c = c' := Fin.ext hb
  obtain rfl : t = t' := Fin.ext (by dsimp only at hw hl; omega)
  rfl

/-- **The sum of a row is loaded as it was stored**: `n = 0` of the residuals, 1 of X1, by group `g`, for row `R` of the tile. -/
theorem sum_loaded (B : W.Begun) (hx : W.tag u j = some x) (hl : W.base u j + x.1.log.len ≤ (X.all u).length) (hh : X.Here u (W.base u j + x.1.log.len)) {pc o : Nat} {r : Rel} (hit : x.1.log.loadsOn pc o r = true)
    {n g R s : Nat} (hn : n < 2) (hg : g < 2) (hR : R < 64) (hA : o + r.at (W.who u).w (W.who u).l = 225280 + 512 * n + 256 * g + 4 * R) (hs : j + (W.who u).skip = 7 + s)
    (hv : v.1 = u.1) (hb : (W.who v).b = (W.who u).b) (hw : (W.who v).w = 4 + 4 * g + R / 16) (hL : (W.who v).l = 4 * (R % 8)) (hy : W.tag v j' = some y) (hj : j' + (W.who v).skip = 7 + (6 * s + 5))
    {m : Nat} (hput : y.1.log.storesAt m (225280 + 512 * n + 256 * g + 32 * (R / 8 % 2)) .sum = true) (hlt : (y.1.log.put m 1).eval (W.val v j') < 2 ^ 32) :
    W.val u j (x.1.log.at pc 0 0) = (y.1.log.put m 1).eval (W.val v j') := by
  obtain ⟨it, hi, hon, hp, ⟨ds, a, hln, hlen⟩, hgot⟩ := Log.loads_on hit
  obtain ⟨it2, hi2, -, hp2, hq2, hq3, hput⟩ := Log.stores_item hput
  have hio := Tag.item_lt (W.tag_ok u hx) hi
  rw [hgot, hput]
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 hlen
  have key := fun q (hq : q < 4) => W.loads hx hi hon hp hln (List.nodup_singleton _) (by simp) (by simp) (by simp only [List.length_singleton]; omega) (by simp) (by omega) (hh.mono (by omega)) (k := 0) (by simp) (q := q) (w := 4)
    (f := fun q => (it2.args.getD 1 (.lit 0)).eval (W.val v j') / 256 ^ q % 256) (fun e a q hq U hrf => ?_) hq
  · exact bytes_ext (key 0 (by omega)).1 (by rw [← hput]; exact hlt.trans_eq (by norm_num)) fun q hq => (key q hq).2
  have eA : o + r.at (W.who u).w (W.who u).l + 0 * 4 + q = 225280 + 512 * n + 256 * g + 4 * R + q := by omega
  rw [eA] at hrf ⊢
  obtain ⟨-, -, s', hs', -, v', j1, x', it', hv1, hv2, hv3, U', hx', hj'⟩ := sum_source B U (by omega) (by omega) hrf
  have hsp : sumPlace (225280 + 512 * n + 256 * g + 4 * R + q) = .sm true 4 (225280 + 512 * n + 256 * g + 32 * (R / 8 % 2)) .sum := by unfold sumPlace; congr 1; omega
  have hln' : laneFor (225280 + 512 * n + 256 * g + 4 * R + q) = (4 + 4 * g + R / 16, 4 * (R % 8)) := by unfold laneFor; rw [ite_eq_right (by omega)]; dsimp only; congr 1 <;> omega
  rw [hsp] at U'
  rw [hln'] at hv3
  obtain ⟨hw', hl'⟩ := Prod.mk.inj hv3
  obtain rfl : v' = v := same_thread (hv1.trans hv.symm) (by rw [hb, W.isB, W.isB, hv2]) (hw'.trans hw.symm) (hl'.trans hL.symm)
  obtain rfl : j1 = j' := by omega
  obtain rfl : x' = y := Option.some.inj (U'.tag.symm.trans hy)
  obtain rfl : it' = it2 := by
    obtain ⟨g', el, q', l, h⟩ := hx'
    have := word_order (.inr ⟨g', el, q', l, h⟩) (W.tag_ok _ U'.tag) U'.item hi2 (st := true) (by rw [U'.place]; rfl) (by rw [hp2]; rfl)
    simpa using this
  have P := puts U' (by omega) ⟨hq2, hq3⟩ (by rw [hw, hL]; simp only [Rel.at]; omega)
  have eB : 225280 + 512 * n + 256 * g + 32 * (R / 8 % 2) + Rel.sum.at (W.who v').w (W.who v').l + q = 225280 + 512 * n + 256 * g + 4 * R + q := by rw [hw, hL]; simp only [Rel.at, laneRow]; omega
  have P2 := P.2 q hq
  rw [eB, show sm ⟨S, v'.1⟩ v'.2.1 _ = sm ⟨S, u.1⟩ u.2.1 (225280 + 512 * n + 256 * g + 4 * R + q) by rw [hv2, hv1]] at P2
  exact ⟨P2, P.1⟩
end Ways
end Lachesis.MegaMhc
