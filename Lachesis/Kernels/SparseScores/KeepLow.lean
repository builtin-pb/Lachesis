import Kernels.SparseScores.Keep

/-! # No record writes a byte that stays -/

namespace Lachesis.SparseScores.Pf
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {g : Nat → Nat} {r : Rec} {p q : Nat}

/-! ## The parameters -/

/-- A parameter's byte. -/
def Par (l : Loc) : Prop := ∃ v ∈ pars, ∃ j < v.size, l = .byte v.name none j
/-- What the record read of parameters is what the host gave. -/
def ToldPar (k : KLaunch) (d : KDecoded) (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → (∀ l ∈ fp, Par l) →
  ∀ a, (∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) → ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length

theorem par_line (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = p) (hN : Nat.blt p 1848 = true) {i w x : Nat} {q : Var} (hl : line p = (none, .ld .weak (.sp .param) w [x] (.imm (2 ^ 18 * (i + 1))))) (hq : pars[i]? = some q) (hw : q.size = w) (h0 : 0 < w)
    (hal : q.align % w = 0) (hb : 2 ^ 18 * (i + 1) % w = 0) (hx : held k g x = some (k.arg i)) (hc : chk p (p + 1) 99 [x] [] = true) : (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → ToldPar k d r → Keep k z := by
  have hcode : (env k d t).code[s.pc]? = some (none, .ld .weak (.sp .param) w [x] (.imm (2 ^ 18 * (i + 1)))) := by rw [hp, h.code t hN, hl]
  have hi : i < 12 := (List.getElem?_eq_some_iff.1 hq).1
  have hn : q.name = parName i := (h.dec.shape i hi q hq).2.1
  have he := h.parBytes t (al := w) (n := w) (o := 0) q hq (by omega) h0 (Nat.zero_mod _) hal hb
  rw [Nat.add_zero] at he
  have hpq : d.params[i]? = some q := by rw [h.params]; exact hq
  have nd : (d.params.map (·.name)).Nodup := by rw [h.params, ← h.dec.nonshared]; exact h.dec.names.sublist (List.filter_sublist.map _)
  have hv := KLaunch.field_arg h.admits hpq
  rw [Nat.field, pow_zero, Nat.div_one, hw] at hv
  refine ⟨progress_ld hcode (n := 2 ^ 18 * (i + 1)) rfl (by rw [List.length_singleton, Env.elems_one, he]; rfl), fun r z hv' ht => ?_⟩
  obtain ⟨l, u, y, rfl, hg, hrd, rfl⟩ := valid_ld hcode hv'
  rw [TState.num_of_val (show s.val (env k d t) (.imm (2 ^ 18 * (i + 1))) = some _ from rfl), he] at hg
  cases hg
  obtain ⟨y', rfl, hy⟩ := ht _ (.head _) _ u (.head _) (fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    exact ⟨q, List.mem_of_getElem? hq, j, by rw [hw]; exact List.mem_range.1 hj, by rw [hn, Nat.zero_add]⟩) (k.arg i) (fun j l hl => by
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_range] at hl
    obtain ⟨j', hj', rfl⟩ := hl
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
    simp only [List.getElem_range, Nat.zero_add]
    rw [← hn]
    exact KLaunch.init_arg h.admits nd hpq j)
  simp only [List.length_map, List.length_range] at hy
  have : y = k.arg i := by
    simp only [Loaded] at hrd
    rw [hrd, show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; norm_num, hy]; exact hv
  subst this
  have hu : upd g 99 (g 99) = g := by funext i; unfold upd; split <;> simp_all
  exact ⟨g, hu ▸ hk.move (f := 99) (u := g 99) (xs := [x]) (ex := []) hp (congrArg (· + 1) hp) hc (hk.lt 99) (set_off _ _) (set_on fun w hw => by rw [hu, hx] at hw; exact Option.some.inj hw) (by simp)⟩

/-! ## The branches -/

theorem br (h : Setup k d) (hp : s.pc = p) (hN : Nat.blt p 1848 = true) {x j v : Nat} (hl : line p = (some (x, true), .bra j)) (hx : s.regs x = some v) :
    (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → (∀ x, z.regs x = s.regs x) ∧ z.pc = if v = 0 then p + 1 else j := by
  have hc : (env k d t).code[s.pc]? = some (some (x, true), .bra j) := by rw [hp, h.code t hN, hl]
  have hg : Guard.eval (env k d t) s (some (x, true)) = some (v != 0) := by simp [Guard.eval, TState.val, hx]
  by_cases h0 : v = 0
  · have hg : Guard.eval (env k d t) s (some (x, true)) = some false := by rw [hg, h0]; rfl
    obtain ⟨can, after⟩ := Flow.skip hc hg
    refine ⟨⟨_, _, can⟩, fun r z hv => ?_⟩
    obtain ⟨-, rfl⟩ := after r z hv
    exact ⟨fun _ => rfl, by rw [ite_eq_left h0, ← hp]; rfl⟩
  · have hg : Guard.eval (env k d t) s (some (x, true)) = some true := by rw [hg]; simp [h0]
    refine ⟨(show Can (env k d t) s (.bra j) from ⟨.all, .all, _, _, rfl⟩).valid hc hg, fun r z hv => ?_⟩
    obtain ⟨_, _, hs⟩ := took hc hg hv
    cases hs
    exact ⟨fun _ => rfl, by rw [ite_eq_right h0]⟩

theorem br_one (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = p) (hN : Nat.blt p 1848 = true) {x j : Nat} {P : Prop} [Decidable P] (hl : line p = (some (x, true), .bra j)) (hx : held k g x = some (ind P)) (hm : (need p).contains x = true) {e0 e1 : List Nat}
    (c0 : chk p (p + 1) 99 [] e0 = true) (c1 : chk p j 99 [] e1 = true) (h0 : ¬P → ∀ i ∈ e0, prop k g i) (h1 : P → ∀ i ∈ e1, prop k g i) : One k d t s := by
  obtain ⟨can, after⟩ := br (t := t) h hp hN hl (hk.val hp hm hx)
  refine ⟨can, fun r z hv => ⟨g, ?_⟩⟩
  obtain ⟨hr, hq⟩ := after r z hv
  have hu : upd g 99 (g 99) = g := by funext i; unfold upd; split <;> simp_all
  by_cases hP : P
  · rw [ite_eq_right (ind_ne.2 hP)] at hq
    exact hu ▸ hk.move (f := 99) (u := g 99) (xs := []) (ex := e1) hp hq c1 (hk.lt 99) (fun r _ => hr r) (fun r hr => by cases hr) (by rw [hu]; exact h1 hP)
  · rw [ite_eq_left (ind_eq.2 hP)] at hq
    exact hu ▸ hk.move (f := 99) (u := g 99) (xs := []) (ex := e0) hp hq c0 (hk.lt 99) (fun r _ => hr r) (fun r hr => by cases hr) (by rw [hu]; exact h0 hP)

macro "side" : tactic => `(tactic| (intro hP i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; try (subst hi; simp only [prop]; omega)))
theorem brs (h : Setup k d) (hk : KeepAt k g s) : ∀ p ∈ ([801, 1197, 1318, 1441, 1563, 1700, 1823, 1837] : List Nat), s.pc = p → One k d t s := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · exact br_one h hk hp (by decide) (e0 := [0]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := [8]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := [9]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := [10]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := [11]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := [12]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := [13]) (e1 := []) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)
  · exact br_one h hk hp (by decide) (e0 := []) (e1 := [0]) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by side) (by side)

/-! ## Every line -/

/-- The lines one by one: each has a step, and keeps the table if it was told the parameters right. -/
theorem specials (h : Setup k d) (hk : KeepAt k g s) (hs : special.contains s.pc = true) : (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → ToldPar k d r → Keep k z := by
  have key {L : List Nat} (hL : ∀ p ∈ L, s.pc = p → One k d t s) (hm : s.pc ∈ L) : (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → ToldPar k d r → Keep k z :=
    let ⟨a, b⟩ := hL _ hm rfl; ⟨a, fun r z hv _ => b r z hv⟩
  have split : ∀ p ∈ special, p ∈ ([0, 2, 5] : List Nat) ∨ p ∈ ([801, 1197, 1318, 1441, 1563, 1700, 1823, 1837] : List Nat) ∨ p ∈ alu_lines := by decide +kernel
  rcases split _ (List.contains_iff_mem.1 hs) with hm | hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hp | hp | hp
    · exact par_line h hk hp (by decide) (i := 0) rfl rfl rfl (by decide) rfl (by decide) rfl (by decide +kernel)
    · exact par_line h hk hp (by decide) (i := 2) rfl rfl rfl (by decide) rfl (by decide) rfl (by decide +kernel)
    · exact par_line h hk hp (by decide) (i := 6) rfl rfl rfl (by decide) rfl (by decide) rfl (by decide +kernel)
  · exact key (brs h hk) hm
  · exact key (alus h hk) hm

theorem Keep.valid (h : Setup k d) (hk : Keep k s) (hv : Valid (env k d t) s r z) (ht : ToldPar k d r) : Keep k z := by
  obtain ⟨g, hk⟩ := hk
  cases hs : special.contains s.pc with
  | true => exact (specials h hk hs).2 r z hv ht
  | false =>
    obtain ⟨gd, i, hc, F⟩ := Warp.stepFacts hv
    obtain ⟨hp, hl⟩ := line_at h hc
    refine ⟨g, hk.pass hp hs (fun x hx => F.regs x fun hm => ?_) (fun x hx hg => ?_) (valid_pc h hv)⟩
    · rw [hl, List.contains_iff_mem.2 hm] at hx; cases hx
    · rw [hl] at hx; exact (gives_some hk hc hl hg).2 r z hv x hx

theorem Keep.fails (h : Setup k d) (hk : Keep k s) (hv : Fails (env k d t) s r z) : Keep k z ∧ (r = .fail ⟨[], []⟩ ∨ ∃ s1 q b, Keep k s1 ∧ Valid (env k d t) s1 q b ∧ r = q.fail) := by
  obtain ⟨g, hk⟩ := hk
  have hs : (∀ r b, ¬Valid (env k d t) s r b) → special.contains s.pc = false := fun no => by
    cases hs : special.contains s.pc with
    | false => rfl
    | true => obtain ⟨⟨r, z, hv⟩, -⟩ := specials (t := t) h hk hs; exact (no r z hv).elim
  cases hv with
  | @error gd i left hc no =>
    obtain ⟨hp, hl⟩ := line_at h hc
    refine ⟨⟨g, hk.pass hp (hs no) (fun x hx => ?_) (fun x hx _ => ?_) ?_⟩, .inl rfl⟩
    · rw [hl] at hx; simp only [TState.past]; exact ite_eq_right fun hm => by rw [List.contains_iff_mem.2 hm] at hx; cases hx
    · rw [hl] at hx; simp only [TState.past]; exact ⟨_, ite_eq_left (List.contains_iff_mem.1 hx)⟩
    · simp only [TState.past]; split
      · exact .inr (h.length t)
      · left; unfold nexts; rw [hl]
        split
        · rename_i he; cases he
          obtain ⟨r, z, hv⟩ := (show Can (env k d t) s (.bra _) from ⟨.all, .all, _, _, rfl⟩).valid hc rfl
          exact (no r z hv).elim
        · exact .head _
        · exact .head _
  | @unset gd i r b full regs hc no fill does left =>
    obtain ⟨hp, hl⟩ := line_at h hc
    have k1 := hk.more fill
    refine ⟨⟨g, hk.pass (z := { b with regs := regs }) hp (hs no) (fun x hx => left x fun hm => ?_) (fun x hx hg => ?_) (valid_pc (s := { s with regs := full }) (z := b) h does)⟩, .inr ⟨_, r, b, ⟨g, k1⟩, does, rfl⟩⟩
    · rw [hl, List.contains_iff_mem.2 hm] at hx; cases hx
    · obtain ⟨r', b', hv⟩ := (gives_some hk hc hl hg).1 full r b fill does; exact (no r' b' hv).elim

theorem Keep.start (h : Setup k d) : Keep k (env k d t).start := by
  have hc := h.cta t
  refine ⟨fun i => if i = 0 then t.1.val else 0, fun i => by split <;> omega, fun r hr => ?_, fun i hi => ?_⟩
  · rw [h.initial t]
    have : need (env k d t).start.pc = [0, 1, 2] := by change need 0 = _; decide +kernel
    rw [this] at hr
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, rfl, fun w hw => by cases hw; rfl⟩
    · exact ⟨_, rfl, fun w hw => by cases hw⟩
    · exact ⟨_, rfl, fun w hw => by cases hw⟩
  · change within (ivs i) 0 = true at hi
    unfold ivs at hi; split at hi <;> cases hi

/-! ## The stores -/

theorem out_at {O P X u D L W S : Nat} (hW : W = 18446744073709551616) (hX : X ≤ u) (hu : u < 4294967296) (hD : (D + X) % 4294967296 = u) (hD' : D < 4294967296) (hL : D < L) (hS : P + L ≤ S) (hO : O + 2 * S < W) :
    let x := ((O + 2 * ((P + (W - X)) % W) % W) % W + 2 * u) % W; O ≤ x ∧ x + 2 ≤ O + 2 * S := by
  subst hW; intro x
  have e : (P + (18446744073709551616 - X)) % 18446744073709551616 + X = P ∨ (P < X ∧ (P + (18446744073709551616 - X)) % 18446744073709551616 + X = P + 18446744073709551616) := by omega
  change O ≤ (_ : Nat) ∧ _
  omega

def outs : List (Nat × Nat) := [(1200, 1074), (1321, 1250), (1444, 1428), (1566, 1605), (1703, 1790), (1826, 1967)]
theorem out_lines : ∀ p < 1848, (match (line p).2 with | .st .weak (.sp .global) 2 (.disp x 64 0) [_] => outs.contains (p, x) | .st .weak (.sp .global) .. => false | _ => true) = true := by
  have : (List.range 1848).all (fun p => match (line p).2 with | .st .weak (.sp .global) 2 (.disp x 64 0) [_] => outs.contains (p, x) | .st .weak (.sp .global) .. => false | _ => true) = true := by decide +kernel
  exact fun p hp => List.all_eq_true.1 this p (List.mem_range.2 hp)

theorem out_reg (h : Setup k d) (hk : KeepAt k g s) {x : Nat} (hm : (s.pc, x) ∈ outs) : ∃ v, s.regs x = some v ∧ Arr.out.addr k ≤ v ∧ v + 2 ≤ Arr.out.addr k + Arr.out.size k ∧ v < 2 ^ 64 := by
  obtain ⟨A, hA, h1, h2⟩ := h.host.buffers .out
  have hb := h.admits.below A hA
  have hsz : Arr.out.size k = 2 * (SparseScores.line k * (2 * pairs k)) := rfl
  have fit {b e : Nat} (hb : b < pairs k) (he : e < 2) : (2 * b + e) * SparseScores.line k + SparseScores.line k ≤ SparseScores.line k * (2 * pairs k) := by
    rw [Nat.mul_comm (SparseScores.line k)]
    calc _ = (2 * b + e + 1) * SparseScores.line k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hlt := hk.lt
  have fin {v : Nat} (h : Arr.out.addr k ≤ v ∧ v + 2 ≤ Arr.out.addr k + 2 * (SparseScores.line k * (2 * pairs k))) : Arr.out.addr k ≤ v ∧ v + 2 ≤ Arr.out.addr k + Arr.out.size k ∧ v < 2 ^ 64 := by
    rw [hsz]; exact ⟨h.1, h.2, by omega⟩
  have big : Arr.out.addr k + 2 * (SparseScores.line k * (2 * pairs k)) < 18446744073709551616 := by omega
  simp only [outs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · have r1 : g 1 < pairs k := hk.rel' hp 1 rfl
    have r5 : (g 9 + g 2) % 4294967296 = g 7 := hk.rel' hp 5 rfl
    have r8 : g 9 < SparseScores.line k ∧ g 2 ≤ g 7 := hk.rel' hp 8 rfl
    exact ⟨_, hk.val hp (by decide +kernel) rfl, fin (out_at rfl r8.2 (hlt 7) r5 (hlt 9) r8.1 (fit (e := 0) r1 (by decide)) big)⟩
  · have r1 : g 1 < pairs k := hk.rel' hp 1 rfl
    have r5 : (g 8 + g 4) % 4294967296 = g 7 := hk.rel' hp 4 rfl
    have r8 : g 8 < SparseScores.line k ∧ g 4 ≤ g 7 := hk.rel' hp 9 rfl
    exact ⟨_, hk.val hp (by decide +kernel) rfl, fin (out_at rfl r8.2 (hlt 7) r5 (hlt 8) r8.1 (fit (e := 1) r1 (by decide)) big)⟩
  · have r1 : g 1 < pairs k := hk.rel' hp 1 rfl
    have r5 : (g 9 + g 2) % 4294967296 = g 7 := hk.rel' hp 5 rfl
    have r8 : (g 9 + 384) % 4294967296 < SparseScores.line k ∧ g 2 ≤ (g 7 + 384) % 4294967296 := hk.rel' hp 10 rfl
    exact ⟨_, hk.val hp (by decide +kernel) rfl, fin (out_at rfl r8.2 (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide)) r8.1 (fit (e := 0) r1 (by decide)) big)⟩
  · have r1 : g 1 < pairs k := hk.rel' hp 1 rfl
    have r5 : (g 8 + g 4) % 4294967296 = g 7 := hk.rel' hp 4 rfl
    have r8 : (g 8 + 384) % 4294967296 < SparseScores.line k ∧ g 4 ≤ (g 7 + 384) % 4294967296 := hk.rel' hp 11 rfl
    exact ⟨_, hk.val hp (by decide +kernel) rfl, fin (out_at rfl r8.2 (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide)) r8.1 (fit (e := 1) r1 (by decide)) big)⟩
  · have r1 : g 1 < pairs k := hk.rel' hp 1 rfl
    have r8 : (g 10 + (4294967296 - g 2)) % 4294967296 < SparseScores.line k ∧ g 2 ≤ g 10 := hk.rel' hp 12 rfl
    have b2 := hlt 2; have b10 := hlt 10
    exact ⟨_, hk.val hp (by decide +kernel) rfl, fin (out_at rfl r8.2 (hlt 10) (by omega) (Nat.mod_lt _ (by decide)) r8.1 (fit (e := 0) r1 (by decide)) big)⟩
  · have r1 : g 1 < pairs k := hk.rel' hp 1 rfl
    have r8 : (g 10 + (4294967296 - g 4)) % 4294967296 < SparseScores.line k ∧ g 4 ≤ g 10 := hk.rel' hp 13 rfl
    have b2 := hlt 4; have b10 := hlt 10
    exact ⟨_, hk.val hp (by decide +kernel) rfl, fin (out_at rfl r8.2 (hlt 10) (by omega) (Nat.mod_lt _ (by decide)) r8.1 (fit (e := 1) r1 (by decide)) big)⟩

/-- **A step of a thread as the table has it writes no byte that stays.** -/
theorem Keep.low (h : Setup k d) (hk : Keep k s) (hv : Valid (env k d t) s r z) : Low k r := by
  obtain ⟨g, hk⟩ := hk
  obtain ⟨gd, i, hc, -⟩ := Warp.stepFacts hv
  obtain ⟨hp, hl⟩ := line_at h hc
  have hk1 := kinds _ hp; have hk2 := noparam _ hp; have hk3 := out_lines _ hp
  rw [hl] at hk1 hk2 hk3
  unfold Valid at hv; rw [hc] at hv
  rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
  · refine low_step h hk1 hk2 hs fun n a v e => ?_
    subst e
    split at hk3
    · rename_i x _ e; cases e
      obtain ⟨v, hv, h1, h2, h3⟩ := out_reg h hk (List.contains_iff_mem.1 hk3)
      refine ⟨v, ?_, h1, h2⟩
      simp only [TState.val, hv]
      exact congrArg some (by change ofInt 64 ((v : Int) + 0) = v; rw [Int.add_zero]; exact ofInt_nat h3)
    · cases hk3
    · rename_i hn; exact (hn _ _ _ rfl).elim
  · exact .nil

theorem Low.fail (h : Low k r) : Low k r.fail := ⟨fun st hst b hb => by
  rcases List.mem_append.1 (show st ∈ r.own ++ [[.fail]] from hst) with h1 | h1
  · exact h.1 st h1 b hb
  · obtain rfl := List.mem_singleton.1 h1; simp at hb, h.2⟩

/-- **A record that a thread issues writes no byte that stays**, if the parameters that were loaded before it are as the host gave them. -/
theorem issued_low (h : Setup k d) {rs : List Rec} : ∀ {s : State}, Keep k s → Prog.Later (env k d t) s rs → ∀ {i : Nat} {r : Rec}, rs[i]? = some r → (∀ (i' : Nat) r', i' < i → rs[i']? = some r' → ToldPar k d r') → Low k r := by
  induction rs with
  | nil => intro s _ _ i r hi; simp at hi
  | cons r0 rs ih =>
    rintro s hk ⟨z, s1, hv, hl⟩ i r hi ht
    cases i with
    | zero =>
      obtain rfl : r0 = r := by simpa using hi
      rcases hv with hv | hf
      · exact hk.low h hv
      · obtain rfl | ⟨s1, q, b, k1, hv, rfl⟩ := (hk.fails h hf).2
        · exact Low.nil.fail
        · exact (k1.low h hv).fail
    | succ i =>
      exact ih (hv.elim (fun hv => hk.valid h hv (ht 0 r0 (by omega) rfl)) fun hf => (hk.fails h hf).1) ⟨z, hl⟩ (by simpa using hi) fun i' r' hi' h' => ht (i' + 1) r' (by omega) (by simpa using h')
end

/-! ## What is read of the parameters is right -/

section
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem noparam_body (h : Setup k d) : d.body.all (fun gi => !Warp.writesParam gi.2) = true := by
  rw [h.dec.body, List.all_map, List.all_eq_true]
  intro p hp
  rw [Function.comp, noparam p (List.mem_range.1 hp)]; rfl

/-- A read of parameters in an admitted execution, whole or as far as it is done, returns what the host gave. -/
theorem told_event (h : Setup k d) (hl : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)) (he : (k.prog d).ExecutesUpTo runs H) (ha : H.Admitted) {e : E} {t : Thread k} {i k' : Nat} {fp : Fp} {s : Strength Rd} {v : Val}
    (hev : H.ev e = .own t (t, i) k' (.acc ⟨fp, .read s .ret v⟩)) (hf : ∀ l ∈ fp, Par l) {a : Nat} (hi : ∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) : ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length :=
  load_of_inits he ha hev hi fun w l hrf => by
    have hin := (ha.wf.rf_wf w l e hrf).2.2.2
    simp only [Exec.In, Exec.fp, hev, Ev.fp] at hin
    obtain ⟨v, hv, b, -, rfl⟩ := hf l hin
    exact Warp.param_reads h.dec.paired h.dec.names (noparam_body h) hl he ha (by rw [he.space]; exact Warp.param_space (d := d) (by rw [h.params]; exact hv) b) hrf
end
end Lachesis.SparseScores.Pf
