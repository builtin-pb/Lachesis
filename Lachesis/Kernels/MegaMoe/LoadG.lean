import Kernels.MegaMoe.LoadF

/-! # What the matrix unit reads of the stages -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The bytes of a matrix that a side reads are of one block, each where `Q` says of its row. -/
theorem side_rows (h : Setup k d C) {t : Thread k} {cc : Lachesis.Side Loc} (hc : ∃ i < 2, ∀ q, 1024 ≤ q → q < 1024 + smBytes → cc.sh ((env k d t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) {v m m' e K lo : Nat} {P : Nat → Bool} (he : e = 1) (hK : K = 32) (hb : lo + 128 * m' ≤ smBytes)
    (hv : (Desc.of v).any (fun dc => (List.range m').all fun r => (List.range 32).all fun q => Nat.ble (1024 + lo + 128 * r) (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + lo + 128 * r + 128)) = true) (hm : m ≤ m') {ls : List Loc}
    (hl : ((Desc.of v).bind fun dc => ((List.range m).flatMap fun r => ((List.range K).filter P).flatMap fun q => (List.range e).map fun j => (env k d t).window + dc.address false e r q + j).mapM fun a => do let (w, a) ← cc.sh a; (env k d t).locate w 1 a) = some ls) :
    ∃ i < 2, ∀ l ∈ ls, ∃ o, l = sm (ld t.1 + i) o ∧ lo ≤ o ∧ o < lo + 128 * m := by
  subst he hK
  obtain ⟨i, hi, hc⟩ := hc
  refine ⟨i, hi, fun l hll => ?_⟩
  obtain ⟨dc, hdc, hv⟩ := (Option.any_eq_true _ _).1 hv
  rw [hdc, Option.bind_some] at hl
  obtain ⟨x, hx, hx2⟩ := mapM_mem hl l hll
  obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hx
  obtain ⟨q, h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h4
  have h1 := List.mem_range.1 h1
  have h3 := (List.mem_filter.1 h3).1
  obtain rfl : j = 0 := by have := List.mem_range.1 h5; omega
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 hv r (List.mem_range.2 (by omega))) q h3
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h6
  have hsm : smBytes = 205940 := rfl
  generalize dc.address false 1 r q = v at *
  rw [Nat.add_zero, hc v (by omega) (by omega)] at hx2
  obtain ⟨⟨w', a'⟩, h7, hx2⟩ := bind_iff.1 hx2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h7)
  obtain ⟨c', o', h10, -, h8, h9, rfl⟩ := h.both_inv t hx2
  obtain ⟨rfl, rfl⟩ := adr_same h10 hi h8 (by omega) h9
  exact ⟨_, rfl, by omega, by omega⟩

/-- What a product reads of shared memory: rows of its weights, or of its tokens. -/
theorem mma_rows (h : Setup k d C) {t : Thread k} {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) {va vx vb n code ia ib j la lb : Nat} {acc : Bool} (hn : n / 2 ≤ 120) (ha : la + 16384 ≤ smBytes) (hb : lb + 15360 ≤ smBytes)
    (hx : (Desc.of vx).any (fun dc => (List.range 128).all fun r => (List.range 32).all fun q => Nat.ble (1024 + la + 128 * r) (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + la + 128 * r + 128)) = true)
    (hy : (Desc.of vb).any (fun dc => (List.range 120).all fun r => (List.range 32).all fun q => Nat.ble (1024 + lb + 128 * r) (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + lb + 128 * r + 128)) = true) {rs : List (List Loc × AsyncOperand)}
    (hr : (env k d t).mmaReads (mmaX va vx vb n code ia ib acc) ss j = some rs) {p : List Loc × AsyncOperand} (hp : p ∈ rs) {c o : Nat} (hm : sm c o ∈ p.1) :
    ld t.1 = ld c ∧ ((∀ l ∈ p.1, ∃ o', l = sm c o') ∧ (la ≤ o ∧ o < la + 16384 ∨ lb ≤ o ∧ o < lb + 128 * (n / 2))) := by
  obtain ⟨hlen, hsd⟩ := side_of h hs
  have one : ∀ {ls : List Loc} {lo m : Nat}, (∃ i < 2, ∀ l ∈ ls, ∃ o, l = sm (ld t.1 + i) o ∧ lo ≤ o ∧ o < lo + 128 * m) → sm c o ∈ ls → ld t.1 = ld c ∧ (∀ l ∈ ls, ∃ o', l = sm c o') ∧ lo ≤ o ∧ o < lo + 128 * m := fun {ls lo m} ⟨i, hi, h1⟩ h2 => by
    obtain ⟨o1, h3, h4⟩ := h1 _ h2
    obtain ⟨rfl, rfl⟩ := sm_inj h3
    exact ⟨by unfold ld; omega, fun l hl => let ⟨o2, h5, _⟩ := h1 l hl; ⟨o2, h5⟩, h4⟩
  unfold Env.mmaReads at hr
  obtain ⟨cc, hcc, hr⟩ := bind_iff.1 hr
  have hcm := List.mem_of_getElem? hcc
  obtain ⟨as, has, hr⟩ := bind_iff.1 hr
  obtain ⟨bs, hbs, hr⟩ := bind_iff.1 hr
  have tms : ∀ {ts : List Nat} {ls : List Loc}, ((ts.mapM ((env k d t).locate (.sp .tmem) 1)).bind fun x => x.mapM cc.tm) = some ls → sm c o ∈ ls → False := fun h1 h2 => by
    obtain ⟨xs, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨l0, h5, h6⟩ := mapM_mem h4 _ h2
    obtain ⟨_, -, h7⟩ := mapM_mem h3 _ h5
    exact side_ns h hs hcm h6 (tmem_ns h7) _ _ rfl
  have mats : p ∈ as :: bs → ld t.1 = ld c ∧ ((∀ l ∈ p.1, ∃ o', l = sm c o') ∧ (la ≤ o ∧ o < la + 16384 ∨ lb ≤ o ∧ o < lb + 128 * (n / 2))) := fun hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 has
      rw [hlen] at h1
      have := one (side_rows h (hsd cc hcm) (e := (mmaX va vx vb n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) (by omega) hx (m := 256 / 2) (by decide) h1) hm
      exact ⟨this.1, this.2.1, .inl this.2.2⟩
    · obtain ⟨c', hc', h0⟩ := mapM_mem hbs _ hp
      obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      rw [hlen] at h1
      have := one (side_rows h (hsd c' hc') (e := (mmaX va vx vb n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) (by omega) hy (m := n / 2) hn h1) hm
      exact ⟨this.1, this.2.1, .inr this.2.2⟩
  cases acc
  all_goals
    dsimp only [mmaX] at hr
    simp only [ite_true, Bool.false_eq_true, ite_false] at hr
    obtain ⟨cs, hcs, hr⟩ := bind_iff.1 hr
    obtain ⟨f1, h1, hr⟩ := bind_iff.1 hr
    obtain ⟨f2, h2, hr⟩ := bind_iff.1 hr
    cases hr
    rcases List.mem_append.1 hp with hp | hp
    swap
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact tms h1 hm
      · exact tms h2 hm
    rcases List.mem_append.1 hp with hp | hp
    · exact mats hp
  · cases hcs; cases hp
  · exfalso
    obtain ⟨ds, h1, rfl⟩ := Option.map_eq_some_iff.1 hcs
    split at hp
    · cases hp
    · rw [List.mem_singleton.1 hp] at hm
      obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem h1 _ hm
      obtain ⟨l1, h9, h8⟩ := bind_iff.1 h8
      exact side_ns h hs hcm h8 (tmem_ns h9) _ _ rfl

/-- The rows of tokens that a product takes are those of its descriptor. -/
theorem mma_n {t : Thread k} {s : State} {a x b i en sa sb : Src Nat} {vi : Nat} {X : Mma} (h4 : s.val (env k d t) i = some vi) (hX : (env k d t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some X) : ∃ z, IDesc.scaled vi = some z ∧ X.n = z.1.n := by
  cases hz : IDesc.scaled vi with
  | none =>
    unfold Env.mmaOf at hX
    simp only [h4, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hX
    obtain ⟨_, -, hX⟩ := Option.bind_eq_some_iff.1 hX
    cases hX
  | some z =>
    obtain ⟨q, code, ia, ib⟩ := z
    refine ⟨_, rfl, ?_⟩
    unfold Env.mmaOf at hX
    simp only [h4, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hX
    casesm* _ ∧ _, ∃ _, _
    subst_vars; rfl

namespace World
/-- **What the matrix unit reads of the stages**, at one of its lines: one kind of what fills a stage, in one block of the pair, in the turn's stage. -/
theorem take_at {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i δ : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ) ∈ takeL) {un : List (Access Loc Nat .unit)} (hun : un ∈ rc.unit) {b0 : Access Loc Nat .unit} (hb0 : b0 ∈ un) (hw : b0.op.writes = false) {c o : Nat} (hm : sm c o ∈ b0.fp) :
    (rk t = 0 ∧ wp t = 6 ∧ ld t.1 = ld c) ∧ (∀ l ∈ b0.fp, ∃ o', l = sm c o') ∧ ∃ j ∈ [3, 4, 5, 6], stOff j ((W.ρ t i 132000 + δ) % 5) ≤ o ∧ o < stOff j ((W.ρ t i 132000 + δ) % 5) + (if j = 3 then 64 * ((W.ρ t i 16708 + 15) / 16 * 16) else stLen j) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hok := List.all_eq_true.1 takes_ok _ hx
  have hs5 : (W.ρ t i 132000 + δ) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hsm : smBytes = 205940 := rfl
  unfold takeOk at hok
  simp only at hok
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok
  obtain ⟨h24, hok⟩ := hok
  -- an operand's value by trying, with the number of the turn's stage
  have look : ∀ {tm : Term} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool}, (onTurn (W.pc t i) tm && tryAt (W.pc t i) tm P) = true → ∃ σ : Nat → Nat, σ 132000 = W.ρ t i 132000 ∧ P (wp t) (rk t) (ln t) σ (tm.eval (W.ρ t i)) = true := fun h => by
    rw [Bool.and_eq_true] at h
    obtain ⟨σ, h1, h2⟩ := tried hi hp h24 h.2
    obtain ⟨u, h3, h4⟩ := List.any_eq_true.1 h.1
    rw [Nat.beq_eq] at h4; subst h4
    exact ⟨σ, h2 _ h3 (by decide), h1⟩
  split at hok
  · -- a copy of scales
    rename_i sh a o1 b hln
    have hln' : line (W.st t i).pc = _ := hln
    rw [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨rfl, hok⟩ := hok
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 hok
    obtain ⟨σ, h1, h2⟩ := look b2
    simp only [h1, Bool.and_eq_true, Nat.beq_eq] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    obtain ⟨n, hn, hjn⟩ : ∃ n, tb.eval (W.ρ t i) = cpV n ∧ n < 15 ∧ ∃ j ∈ [4, 6], stOff j ((W.ρ t i 132000 + δ) % 5) ≤ 196608 + 512 * n ∧ 196608 + 512 * n + 512 ≤ stOff j ((W.ρ t i 132000 + δ) % 5) + stLen j := by
      generalize (W.ρ t i 132000 + δ) % 5 = s at h5 hs5 ⊢
      cases hc : (Nat.beq (W.pc t i) 2170 || Nat.beq (W.pc t i) 2269) with
      | true =>
        rw [hc] at h5
        simp only [Bool.cond_true, Nat.beq_eq] at h5
        exact ⟨_, h5, by omega, 6, by decide, by simp only [stOff, stLen, show Nat.beq 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl, Bool.cond_false]; omega⟩
      | false =>
        rw [hc] at h5
        simp only [Bool.cond_false, Bool.or_eq_true, Nat.beq_eq] at h5
        have e : ∀ s, stOff 4 s = 196608 + 1024 * s := fun _ => rfl
        have e' : stLen 4 = 1024 := rfl
        rcases h5 with h5 | h5 <;> exact ⟨_, h5, by omega, 4, by decide, by rw [e, e']; omega⟩
    obtain ⟨hn, j, hj, h6, h7⟩ := hjn
    obtain ⟨v0, w, dc, ss, -, g2, g3, g4, -, -, g5⟩ := N.rec_cp hln' hv
    rw [rd_ok N.win N.lt32 N.on.2 b1, ‹tb.eval _ = _›] at g2
    cases g2
    obtain ⟨cc, hc, q, -, ls, cs, u, rfl, g6, -⟩ := g5 un hun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
    rcases hb0 with rfl | rfl
    swap
    · cases hw
    have hmid := List.all_eq_true.1 stage_cps n (List.mem_range.2 hn)
    rw [g3, Option.any_some] at hmid
    obtain ⟨lls, g7, rfl⟩ := Option.map_eq_some_iff.1 g6
    obtain ⟨i2, hi2, hsh⟩ := (side_of W.set g4).2 cc hc
    have key : ∀ l ∈ lls.flatten, ∃ o, l = sm (ld t.1 + i2) o ∧ 196608 + 512 * n ≤ o ∧ o < 196608 + 512 * n + 512 := fun l hl => by
      obtain ⟨l1, g8, g9⟩ := List.mem_flatten.1 hl
      obtain ⟨⟨r, j⟩, k1, k2⟩ := mapM_mem g7 _ g8
      have k3 := List.all_eq_true.1 hmid _ k1
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at k3
      simp only at k2
      generalize dc.address false 4 r j = v1 at *
      obtain ⟨⟨w', a'⟩, k4, k2⟩ := bind_iff.1 k2
      rw [hsh v1 (by omega) (by omega)] at k4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k4)
      obtain ⟨j', k5, k6⟩ := mem_bytes k2 g9
      obtain ⟨c', o', k7, -, k8, k9, rfl⟩ := W.set.both_inv t k6
      rw [adr_add] at k9
      obtain ⟨rfl, rfl⟩ := adr_same k7 hi2 k8 (by omega) k9
      exact ⟨_, rfl, by omega, by omega⟩
    obtain ⟨o1, k1, k2⟩ := key _ hm
    obtain ⟨rfl, rfl⟩ := sm_inj k1
    refine ⟨⟨h3, h4, by unfold ld; omega⟩, fun l hl => let ⟨o2, h5, _⟩ := key l hl; ⟨o2, h5⟩, j, ?_, by omega, ?_⟩
    · exact (by decide : ∀ j ∈ [4, 6], j ∈ [3, 4, 5, 6]) j hj
    · rw [ite_eq_right ((by decide : ∀ j ∈ [4, 6], j ≠ 3) j hj)]; omega
  · -- a product
    rename_i kd a o1 y aT b ii ms sa oa sb ob en hln
    have hln' : line (W.st t i).pc = _ := hln
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hsh, hy⟩, hb⟩, hii⟩ := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at hsh
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hsh
    obtain ⟨ty, y1, y2⟩ := (Option.any_eq_true _ _).1 hy
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 hb
    obtain ⟨ti, i1, i2⟩ := (Option.any_eq_true _ _).1 hii
    obtain ⟨σ, h1, h2⟩ := look y2
    obtain ⟨τ, h1', h2'⟩ := look b2
    simp only [h1, Bool.and_eq_true, Nat.beq_eq] at h2
    simp only [h1'] at h2'
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    obtain ⟨q1, q2, q3⟩ := List.any_eq_true.1 h5
    obtain ⟨q1', q2', q3'⟩ := List.any_eq_true.1 h2'
    rw [Nat.beq_eq] at q3 q3'
    have hrow := List.all_eq_true.1 stage_rows _ (List.mem_range.2 hs5)
    rw [Bool.and_eq_true] at hrow
    have hh := (told' TN hi hp).height ⟨_, _, _, _, _, _, _, _, _, _, congrArg Prod.snd hln⟩
    rw [Bool.and_eq_true] at i2
    have hinst := List.all_eq_true.1 i2.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
    rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega] at hinst
    rw [← only_eval i2.1] at hinst
    have vi := rd_ok N.win N.lt32 N.on.2 i1
    -- the shape of the product, from the table of units
    have hu := List.all_eq_true.1 units_ok _ (List.mem_range.2 N.lt)
    change unitOk (W.pc t i) = true at hu
    unfold unitOk at hu
    rw [hln] at hu
    simp only [Bool.and_eq_true, Option.any_eq_true] at hu
    obtain ⟨⟨⟨⟨-, ta, a1, a2⟩, -⟩, -⟩, ti', i1', i2'⟩ := hu.1
    obtain ⟨⟨-, ts, s1, s2⟩, tr, r1, r2⟩ := hu.2
    obtain ⟨_, a3, -⟩ := tried hi hp h24 a2
    simp only [Bool.or_eq_true, Nat.beq_eq] at a3
    rw [i1] at i1'; cases i1'
    have hinst' : isInst (ti.eval (W.ρ t i)) = true := by
      have := List.all_eq_true.1 i2'.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
      rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega] at this
      rw [only_eval i2.1]; exact this
    obtain ⟨te, -, hen⟩ := N.reads hln' en (by simp [Instr.srcs])
    have lit : ∀ {q : Src Nat} {tm : Term} {m : Nat}, rd (bankAt (W.pc t i)) q = some tm → sameT (strip tm) (.lit m) = true → (W.st t i).val (env k d t) q = some m := fun h1 h2 => by
      rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
    obtain ⟨X, ss, rs, ds, v1, u1, g1, g2, g3, rfl⟩ := N.rec_mma hln' hv
    obtain ⟨z, hz1, hz2⟩ := mma_n vi g1
    rw [hz1, Option.any_some, Nat.beq_eq] at hinst
    obtain ⟨n1, ia, ib, acc, g4, rfl⟩ := mma_is W.set (rd_ok N.win N.lt32 N.on.2 a1) (rd_ok N.win N.lt32 N.on.2 y1) (rd_ok N.win N.lt32 N.on.2 b1) vi hen (lit s1 s2) (lit r1 r2) a3 hinst' g1
    have hn1 : n1 = (W.ρ t i 16708 + 15) / 16 * 16 := hz2.trans hinst
    obtain ⟨j1, g5, rfl⟩ := List.mem_map.1 hun
    obtain ⟨g6, -⟩ := g3 j1 (List.mem_range.1 g5)
    rcases List.mem_append.1 hb0 with hb0 | hb0
    · obtain ⟨⟨p, q⟩, g7, rfl⟩ := List.mem_map.1 hb0
      have hA := List.all_eq_true.1 hrow.1 q1 q2
      have hB := List.all_eq_true.1 hrow.2 q1' q2'
      rw [← q3] at hA
      rw [← q3'] at hB
      have e5 : ∀ s, stOff 5 s = 114688 + 16384 * s := fun _ => rfl
      have e3 : ∀ s, stOff 3 s = 37888 + 15360 * s := fun _ => rfl
      obtain ⟨r1, r2, r3⟩ := mma_rows W.set g2 (by omega) (by omega) (by omega) hA hB g6 (List.fst_mem_of_mem_zipIdx g7) hm
      refine ⟨⟨h3, h4, r1⟩, r2, ?_⟩
      rcases r3 with r3 | r3
      · exact ⟨5, by decide, by rw [e5]; exact r3.1, by rw [e5]; exact r3.2⟩
      · refine ⟨3, by decide, by rw [e3]; exact r3.1, ?_⟩
        rw [e3, ite_eq_left rfl]
        have := r3.2
        rw [hn1] at this; omega
    · split at hb0
      · cases hb0
      · rw [List.mem_singleton.1 hb0] at hw; cases hw
  · cases hok
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.take_at
