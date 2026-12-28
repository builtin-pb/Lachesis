import Kernels.MegaMhc.CellEnds

/-! # The word of the tickets

Warp 0's elected lane zeroes it before the block's barrier, and after that Norm's lanes 0 add to it, by strong atomics. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- A draw. -/
def draws (i : Instr Nat) (as : List Term) : Bool := match i, as with
  | .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .shared) 4 (.alu (.add 32)) _ _ [_], [.lit 227612, _] => true
  | _, _ => false
set_option maxRecDepth 100000 in
private theorem ticket_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with
    | some (.sm true 4 226588 .none) => match t with
      | .first 0 true => plainly (lines it.pc).2 && stores (lines it.pc).2
      | .tick .. | .tickEnd _ => draws (lines it.pc).2 it.args
      | _ => false
    | _ => true) = true := by decide +kernel

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {wr : Bool}

/-- A draw is one relaxed addition to the word. -/
theorem Use.draw (U : W.Use e u j x it (.sm true 4 226588 .none) wr) (ht : (∃ i c, x.1 = .tick i c) ∨ ∃ z, x.1 = .tickEnd z) (hm : X.H.IsMemOp e) :
    ∃ y v, X.H.ev e = .own u (u, W.base u j + it.o) 0 (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226588 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [y] 4) (some .ret) v⟩) := by
  have hc := List.all_eq_true.1 (List.all_eq_true.1 ticket_all x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
  rw [U.place] at hc
  have hc : draws (lines it.pc).2 it.args = true := by rcases ht with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hc <;> exact hc
  obtain ⟨i0, k0, z0, h0⟩ : ∃ i0 k0 z0, X.H.ev i0 = .own u (u, W.base u j + it.o) k0 z0 := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h0
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have ho : it.on = none := by
    have hp := U.place
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have K := W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hi.le (Run.here h0))
  have A := (K.item it U.item le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) ho
  generalize (lines it.pc).2 = i at hc A
  generalize it.args = as at hc A
  unfold draws at hc
  split at hc
  · obtain ⟨v, _, rfl, -⟩ := At.atom_shared (X.setup u.1) (o := 226588) A rfl (by decide) (by decide)
    rcases U.step with ⟨k, z, h⟩ | ⟨i, b, z, h, h'⟩
    · obtain ⟨r', m, hr', hz⟩ := Run.own_pos h
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      rcases k with _ | k <;> simp at hz
      rcases m with _ | m <;> simp at hz
      subst hz; exact ⟨_, _, h⟩
    · obtain ⟨u', i', m, j', r', b0, z', name, h1, h2, h3, -⟩ := Run.unit_pos h
      rw [h'] at h3
      injection h3 with h3 h6
      subst h3; cases h6
      obtain rfl := Option.some.inj (hr.symm.trans h1)
      simp at h2
  · cases hc
/-- The first word, zero, is a plain store. -/
theorem Use.zero (U : W.Use e u j x it (.sm true 4 226588 .none) wr) (ht : x.1 = .first 0 true) : plainly (lines it.pc).2 = true ∧ stores (lines it.pc).2 = true := by
  have hc := List.all_eq_true.1 (List.all_eq_true.1 ticket_all x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
  rw [U.place, ht] at hc
  exact Bool.and_eq_true .. ▸ hc

/-- **Nothing races at the word of the tickets.** -/
theorem ticket_safe (W : Ways X) (κ : Fin S.launches.length) (c : Nat) {o : Nat} (ho : 226588 ≤ o ∧ o < 226592) : ¬X.H.RaceAt (sm ⟨S, κ⟩ c o) := by
  rintro ⟨a, b, wa, mb, ia, ib, la, lb, su, at_, h1, h2, -⟩
  have hne := Exec.ne_of_conflict wa ia su at_
  -- each is the store of zero or a draw
  have two : ∀ {e : X.E}, ¬X.H.IsInit e → X.H.IsMemOp e → X.H.In e (sm ⟨S, κ⟩ c o) → ∃ (t : Thread ⟨S, κ⟩) (i k : Nat) (fp : List Loc) (op : Op Empty .thread), t.1.val = c ∧ X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k (.acc ⟨fp, op⟩) ∧ X.H.tcgen05 e = false ∧ X.H.proxy e = .generic ∧ X.Inside κ c e ∧
      (((W.who ⟨κ, t⟩).w = 0 ∧ (W.who ⟨κ, t⟩).el = true ∧ i < W.gate ⟨κ, t⟩ ∧ (∀ {e' k' b'}, X.H.ev e' = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k' (.acc b') → e = e')) ∨
        W.gate ⟨κ, t⟩ < i ∧ fp = smw ⟨S, κ⟩ c 226588 4 ∧ ∃ y v, op = .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [y] 4) (some .ret) v) := by
    intro e hi hm hl
    obtain ⟨t, j, x, it, p, wr, rfl, U, D, hits⟩ := W.shared_all hi hm hl
    have hp : p = .sm true 4 226588 .none ∧ (x.1 = .first 0 true ∨ (∃ i c, x.1 = .tick i c) ∨ ∃ z, x.1 = .tickEnd z) := by
      have hL := (W.fits ⟨κ, t⟩).l
      have at_row : ∀ {a}, a < 8 → (Rel.row a).at (W.who ⟨κ, t⟩).w (W.who ⟨κ, t⟩).l < 8192 := fun {a} h => by
        have := Nat.xor_lt_two_pow (n := 3) (show (W.who ⟨κ, t⟩).l / 4 < 2 ^ 3 by omega) (show a < 2 ^ 3 by omega)
        simp only [Rel.at, laneRow]; omega
      have at_comb : ∀ {a}, a < 4 → (Rel.comb a).at (W.who ⟨κ, t⟩).w (W.who ⟨κ, t⟩).l < 4096 := fun {a} h => by
        have := Nat.xor_lt_two_pow (n := 2) (show (W.who ⟨κ, t⟩).l / 8 < 2 ^ 2 by omega) (show a < 2 ^ 2 by omega)
        simp only [Rel.at, laneRow]; omega
      cases D with
      | setTicket ht hp => exact ⟨hp, .inl ht⟩
      | ticket ht hp => exact ⟨hp, .inr ht⟩
      | residual _ _ _ _ hv h => have : o < _ + 32768 := h.trans_lt (put_in (b := .residual) hv).2; omega
      | newResidual _ _ _ _ hv h => have : o < _ + 32768 := h.trans_lt (put_in (b := .newResidual) hv).2; omega
      | x _ _ _ _ hv h => have : o < _ + 8192 := h.trans_lt (put_in (b := .x) hv).2; omega
      | y _ _ _ _ hv h => have : o < _ + 8192 := h.trans_lt (put_in (b := .y) hv).2; omega
      | fn _ _ _ _ hv h => have : o < _ + 12288 := h.trans_lt (put_in (b := .fn) hv).2; omega
      | @mul q k h i s m j _ _ hk _ _ hm' ho' => have := (put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * h) (show 32 * i + 3072 * s + 128 * m + j < 12288 by omega)).2; rw [← ho'] at this; change o < _ + 12288 at this; omega
      | @coef b z v a ht hb _ _ hv h =>
        have h2 := put_in (o := b.slots + b.box * z) hv
        rw [← h] at h2
        have := (coef_round hb (by rcases ht with ⟨-, rfl, -⟩ | ⟨q, last, -, rfl, -⟩ <;> omega) h2.1 h2.2).2.1
        omega
      | @row g q k r h c v _ ht hk _ hv ho' => have hw := U.who; unfold Who.At at hw; rw [ht] at hw; have w1 := hw.1; have w2 := hw.2.1; have w3 := hw.2.2.1; have := at_row (a := 2 * c + g) (by omega); omega
      | @rowX g q k h c v _ ht hk _ hv ho' => have hw := U.who; unfold Who.At at hw; rw [ht] at hw; have w1 := hw.1; have w2 := hw.2.1; have w3 := hw.2.2.1; have := at_row (a := 2 * c + g) (by omega); omega
      | prePost _ hb hh _ _ hv h => simp only [Rel.at, laneRow] at h; rcases hb with rfl | rfl <;> simp only [Buf.slots] at h <;> omega
      | comb _ hh _ _ hv h => have := at_comb hh.2; omega
      | sum ht hh _ _ hv h => have hw := U.who; unfold Who.At at hw; rw [ht] at hw; have w1 := hw.1; have w2 := hw.2.1; have w3 := hw.2.2.1; simp only [Rel.at, laneRow] at h; omega
      | drain _ hh _ _ hv h | lane _ hh _ _ hv h => simp only [Rel.at, laneRow] at h; omega
      | _ => omega
    obtain ⟨rfl, ht⟩ := hp
    have I : X.Inside κ t.1 e := X.inside_of hi ⟨_, hl⟩ fun l hl => by
      obtain ⟨l', rfl, -, q, -, rfl⟩ := hits l hl
      exact ⟨_, byte_sm (k := ⟨S, κ⟩) ..⟩
    have hw := U.who; unfold Who.At at hw
    have hs := W.skip_le ⟨κ, t⟩
    rcases ht with ht | ht
    · obtain ⟨k, fp, op, h, hP⟩ := U.own_of (U.zero ht) hm
      rw [ht] at hw
      obtain ⟨g1, g2, g3, -⟩ := hw
      have h8 := W.base_lt ⟨κ, t⟩ U.tag (j' := 6 - (W.who ⟨κ, t⟩).skip) (by omega)
      have := Tag.item_lt (W.tag_ok ⟨κ, t⟩ U.tag) U.item
      refine ⟨t, _, k, fp, op, rfl, h, ?_, ?_, I, .inl ⟨by omega, (g3 (by omega)).symm, by unfold gate; omega, fun h' => U.own_one_of (U.zero ht) h h'⟩⟩
      all_goals rcases hP with ⟨-, _, rfl⟩ | ⟨-, _, rfl⟩ <;> first | exact proxy_own h (by simp) | simp [Exec.tcgen05, h]
    · obtain ⟨y, v, h⟩ := U.draw ht hm
      have h7 : 7 ≤ j + (W.who ⟨κ, t⟩).skip := by
        by_contra h
        have h3 : (W.who ⟨κ, t⟩).sched (j + (W.who ⟨κ, t⟩).skip) = some x := U.tag
        unfold Who.sched at h3
        rw [ite_eq_left (by omega)] at h3
        cases h3
        rcases Nat.lt_or_eq_of_le (show j + (W.who ⟨κ, t⟩).skip ≤ 6 by omega) with h4 | h4
        · have := (W.who ⟨κ, t⟩).early_opens h4; dsimp only at ht; rcases ht with ⟨_, _, ht⟩ | ⟨_, ht⟩ <;> rw [ht] at this <;> cases this
        · rw [h4] at ht
          have := (W.who ⟨κ, t⟩).goes_go
          rcases ht with ⟨_, _, ht⟩ | ⟨_, ht⟩ <;> rw [show (W.who ⟨κ, t⟩).goes = _ from ht] at this <;> cases this
      have := W.gate_first h7
      exact ⟨t, _, 0, _, _, rfl, h, by simp [Exec.tcgen05, h], proxy_own h (by simp), I, .inr ⟨by omega, rfl, y, v, rfl⟩⟩
  obtain ⟨t, i, k, fp, op, hc, e1, t1, p1, I1, K1⟩ := two ia (.inr wa) la
  obtain ⟨t', i', k', fp', op', hc', e2, t2, p2, I2, K2⟩ := two ib mb lb
  have cc := hc.trans hc'.symm
  have cause : ∀ {a b : X.E} {t t' : Thread ⟨S, κ⟩} {i i' k k' : Nat} {b1 b2 : Access Loc Empty .thread}, X.H.ev a = .own ⟨κ, t⟩ (⟨κ, t⟩, i) k (.acc b1) → X.H.ev b = .own ⟨κ, t'⟩ (⟨κ, t'⟩, i') k' (.acc b2) → X.H.tcgen05 a = false → X.H.tcgen05 b = false → X.H.proxy a = .generic → X.H.proxy b = .generic → X.Inside κ c a → X.Inside κ c b → a ≠ b → t.1.val = t'.1.val → i < W.gate ⟨κ, t⟩ → W.gate ⟨κ, t'⟩ < i' → X.H.Cause a b := by
    intro a b t t' i i' k k' b1 b2 e1 e2 t1 t2 p1 p2 I1 I2 hne cc g1 g2
    obtain ⟨q, _, _, hq, tq, hv⟩ := W.opened e2 g2
    have h3 := (hv ⟨κ, t⟩ rfl cc).2 e1 g1 t1
    have h4 := h3.trans (Run.path hq e2 (.inl g2) (.inl tq) (.inl t2))
    exact .inl (BaseCause.one_proxy (BasePath.reach h4) hne (p1.trans p2.symm) (.inl p1) (I1.addr.trans I2.addr.symm))
  rcases K1 with ⟨w1, l1, g1, u1⟩ | ⟨g1, rfl, y, v, rfl⟩ <;> rcases K2 with ⟨w2, l2, g2, u2⟩ | ⟨g2, rfl, y', v', rfl⟩
  · have := W.maker_one (u := ⟨κ, t⟩) (u' := ⟨κ, t'⟩) rfl cc (w1.trans w2.symm) l1 l2
    cases this
    rcases Nat.lt_trichotomy i i' with h | rfl | h
    · exact h1 (.inl (BaseCause.one_proxy (BasePath.reach (CausalPo.ordinary (Guide.po_of e1 e2 (.inl h)) t1 t2).base) hne (p1.trans p2.symm) (.inl p1) (I1.addr.trans I2.addr.symm)))
    · exact hne (u1 e2)
    · exact h2 (.inl (BaseCause.one_proxy (BasePath.reach (CausalPo.ordinary (Guide.po_of e2 e1 (.inl h)) t2 t1).base) hne.symm (p2.trans p1.symm) (.inl p2) (I2.addr.trans I1.addr.symm)))
  · exact h1 (cause e1 e2 t1 t2 p1 p2 I1 I2 hne cc g1 g2)
  · exact h2 (cause e2 e1 t2 t1 p2 p1 I2 I1 hne.symm cc.symm g2 g1)
  · refine at_ (.inl ⟨.inr ?_, p1.trans p2.symm, fun _ _ => ⟨fun l => by rw [Exec.In, Exec.In, Exec.fp_own e1, Exec.fp_own e2]; exact Iff.rfl, .inl (I1.addr.trans I2.addr.symm)⟩⟩)
    have c1 := Run.cta_own e1; have c2 := Run.cta_own e2
    have dev : X.H.deviceOf a = X.H.deviceOf b := by unfold deviceOf launchAt cluOf; rw [c1, c2]; dsimp only; rw [cc]
    constructor <;> simp [ScopeIncludes, scope?, acc?, e1, e2, Op.scope?, dev]
end Ways
end Lachesis.MegaMhc
