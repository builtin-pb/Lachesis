import Kernels.FA4Causal.CastSum

/-! # The numbers' way through Tensor Memory -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c w l : Nat} {W : World}
theorem hot_at {t j u m p0 p1 p2 p3 : Nat} {p : List (Nat × Nat)} {x : Entry} (h : x ∈ scale_ W w t j u m p0 p1 p2 p3 p) (hp : p.length = 8) (hx : isTc x.act = true) (hall : ∀ y ∈ scale_ W w t j u m p0 p1 p2 p3 p, y ∈ prog k q c W w l) : ∃ p, (⟨x.t, x.j, 50 * (x.s / 50) + 3, .vote p true⟩ : Entry) ∈ prog k q c W w l := by
  obtain ⟨⟨i, pc, hi, h1⟩, h2⟩ := scale_at h hp hx
  have hot : W.hot w (m + 1) = true := by
    by_contra hot
    have := h2 _ (.head _)
    unfold scale_ at this; dsimp only at this; rw [ite_eq_right hot] at this
    simp at this
  have hs : x.t = t + 1 ∧ x.j = j ∧ 50 * (x.s / 50) + 3 = 50 * u + 3 := by rcases h1 with rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;> dsimp only <;> omega
  rw [hs.1, hs.2.1, hs.2.2]
  exact ⟨p1, hall _ (by unfold scale_; dsimp only; rw [hot]; mm)⟩
/-- Where a part's sums are scaled its vote was for it. -/
theorem hot_vote (hw : 8 ≤ w ∧ w < 12) {x : Entry} (h : x ∈ prog k q c W w l) (hx : isTc x.act = true) (hxj : x.j < W.n k q c (x.t - 1)) : ∃ p, (⟨x.t, x.j, 50 * (x.s / 50) + 3, .vote p true⟩ : Entry) ∈ prog k q c W w l := by
  have h0 := h
  unfold prog at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exfalso
      have : Each (fun x => isTc x.act = false) (before W w l) := by
        unfold before start start8
        rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left hw.2]
        each
        all_goals rfl
      rw [this.all x h] at hx; cases hx
    · obtain ⟨t, m, -, ht, h, hall⟩ := run_part h
      have hall : ∀ y ∈ step k q c W w l t m, y ∈ prog k q c W w l := fun y hy => List.mem_append_left _ (List.mem_append_right _ (hall y hy))
      unfold step at h hall
      rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left hw.2] at h hall
      unfold step8 at h hall
      dsimp only at h hall
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_append.1 h with h | h
            · rcases List.mem_append.1 h with h | h
              · obtain ⟨j, m', -, hj, h, hall'⟩ := run_part h
                have hall : ∀ y ∈ part8 W w t j m', y ∈ prog k q c W w l := fun y hy => hall y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hall' y hy))))))
                unfold part8 at h hall
                by_cases h0 : j = 0
                · rw [ite_eq_left h0] at h
                  exfalso
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl | rfl | rfl <;> cases hx
                · rw [ite_eq_right h0] at h hall
                  dsimp only at h hall
                  rcases List.mem_append.1 h with h | h
                  · exact hot_at h rfl hx fun y hy => hall y (List.mem_append_left _ hy)
                  · exact hot_at h rfl hx fun y hy => hall y (List.mem_append_right _ hy)
              · obtain ⟨i, pc, hi, rfl⟩ := out_at h rfl hx
                exact absurd hxj (Nat.lt_irrefl _)
            · obtain ⟨i, pc, hi, rfl⟩ := out_at h rfl hx
              exact absurd hxj (Nat.lt_irrefl _)
          · exfalso
            obtain ⟨-, h⟩ := mem_only.1 h; obtain rfl := List.mem_singleton.1 h; cases hx
        · exfalso
          obtain ⟨-, h⟩ := mem_only.1 h; obtain rfl := List.mem_singleton.1 h; cases hx
      · exfalso
        unfold answer at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> cases hx
  · exfalso
    unfold fin at h
    rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left hw.2] at h
    unfold fin8 at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> cases hx

end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u s g : Thread k} {i i' j j' m n p c h r t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B B' N : Nat} {fp : Fp}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Hold" => CellHolds k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Ld" => Loaded k q runs P ts F'
set_option quotPrecheck false in
local notation "St" => Stored k q runs P ts F'
set_option quotPrecheck false in
local notation "G_" j => 1000 * ((world runs c).K k q c t1 + t1 + j + 10)

/-- A stored number's event. -/
theorem st_ev (hX : (k.prog d).Executes runs H) {pl : Place} {o v : Nat} (h : St t pl o v) : ∃ x i i0 s a n w N, Doo t x i 0 (.issue .tcSt) i0 ∧ x.place = pl ∧ x.act = .tcst s a n ∧ o < n ∧ H.ev w = .unit i0 ⟨[.cell t.1 (32 * (wp t % 4) + ln t) (a + o)], .write .weak N⟩ ∧ v = N % 2 ^ 32 := by
  obtain ⟨x, i, rc, fp, s, a, n, N, hs, hpl, hx, hu, rfl⟩ := h
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  obtain ⟨h0, h1, h2⟩ : rc.own[0]? = some [.issue .tcSt] ∧ o < n ∧ fp = [.cell t.1 (32 * (wp t % 4) + ln t) (a + o)] := by
    cases hd with
    | tcst hv =>
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_zip_eq_some, Prod.exists] at hu
      obtain ⟨l, v, ⟨h1, -⟩, h3⟩ := hu
      obtain ⟨h4, rfl⟩ := rowCells_get.1 h1
      simp only [Access.mk.injEq] at h3
      exact ⟨rfl, h4, h3.1.symm⟩
  subst h2
  obtain ⟨i0, D⟩ := issue_ev hX hs h0
  obtain ⟨w, hw⟩ := W.unit_write D hs h0 hu
  exact ⟨x, i, i0, s, a, n, w, N, D, hpl, hx, h1, hw, rfl⟩
/-- A loaded number's event. -/
theorem ld_ev (hX : (k.prog d).Executes runs H) {pl : Place} {o : Nat} {v : Val} (h : Ld t pl o v) : ∃ x i i0 s a n w, Doo t x i 0 (.issue .tcLd) i0 ∧ x.place = pl ∧ x.act = .tcld s a n ∧ o < n ∧ H.ev w = .unit i0 ⟨[.cell t.1 (32 * (wp t % 4) + ln t) (a + o)], .read .weak (.feed .tmem) v⟩ := by
  obtain ⟨x, i, rc, fp, s, a, n, hs, hpl, hx, hu⟩ := h
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  obtain ⟨h0, h1, h2⟩ : rc.own[0]? = some [.issue .tcLd] ∧ o < n ∧ fp = [.cell t.1 (32 * (wp t % 4) + ln t) (a + o)] := by
    cases hd with
    | tcld hv =>
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_zip_eq_some, Prod.exists] at hu
      obtain ⟨l, v, ⟨h1, -⟩, h3⟩ := hu
      obtain ⟨h4, rfl⟩ := rowCells_get.1 h1
      simp only [Access.mk.injEq] at h3
      exact ⟨rfl, h4, h3.1.symm⟩
  subst h2
  obtain ⟨i0, D⟩ := issue_ev hX hs h0
  obtain ⟨w, -, hw, -⟩ := W.unit_read D hs h0 hu
  exact ⟨x, i, i0, s, a, n, w, D, hpl, hx, h1, hw⟩

variable (hP : ∀ t, P t = runs t) (hX : (k.prog d).Executes runs H)
include hP hX

/-- What a store leaves. -/
theorem st_holds {o N : Nat} (D : Doo t x i 0 (.issue .tcSt) i0) (hc : t.1.val = c) (hw : H.ev w = .unit i0 ⟨[.cell t.1 r p], .write .weak N⟩) (hT : tau k q c (world runs c) (wp t) x.place = A) : Hold r p (A + 1) (N % 2 ^ 32) := by
  subst hc
  exact W.holds_of hP ⟨_, _, hw⟩ (by simp [Exec.Writes, acc?, hw, Op.writes]) ⟨_, _, _, _, _, _, D, hw, rfl, hT.symm⟩ ⟨N, 0, by simp [Exec.wv, acc?, hw], by simp [Exec.fp, hw], by simp [cut]⟩

/-- What a load returns. -/
theorem ld_gets {v : Val} {o : Nat} (D : Doo t x i 0 (.issue .tcLd) i0) (hc : t.1.val = c) (hw : H.ev w = .unit i0 ⟨[.cell t.1 r p], .read .weak (.feed .tmem) v⟩) (hT : tau k q c (world runs c) (wp t) x.place = A) (hh : Hold r p A o) : v = .num o ∧ o < 2 ^ 32 := by
  subst hc
  have hr : H.Reads w := by simp [Exec.Reads, acc?, hw, Op.reads]
  have hfp : H.fp w = [.cell t.1 r p] := by simp [Exec.fp, hw]
  have rd {b : E} (hrf : H.rf b (.cell t.1 r p) w) := W.reads_ hP ⟨_, _, hw⟩ hr ⟨_, _, _, _, _, _, D, hw, rfl, hT.symm⟩ rfl hh hrf
  obtain ⟨M, h1, h2, h3⟩ := W.got hr fun l hl => by
    rw [hfp] at hl; obtain rfl := List.mem_singleton.1 hl
    exact ⟨_, _, _, _, rfl, fun b hrf => rd hrf⟩
  have h4 := h3 0 _ _ _ _ (by rw [hfp]; rfl) fun b hrf => rd hrf
  rw [hfp] at h2
  have h5 : cut 32 M 0 = M := by unfold cut; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by simpa using h2)
  rw [h5] at h4; subst h4
  exact ⟨by rw [← h1]; simp [Exec.rv, acc?, hw, Op.rv?], by simpa using h2⟩

variable (ht : t1 < (world runs c).T)
include ht

/-- The probabilities that a lane stores. -/
theorem prob_holds {o v : Nat} (hc : s.1.val = c) (hw : wp s < 8) (hj : j < (world runs c).n k q c t1) (hn : n < 4) (h : St s (t1 + 1, j, if n < 3 then 9 + n else 15) o v) :
    o < 16 ∧ Hold (32 * (wp s % 4) + ln s) (128 * (wp s / 4) + 64 + 16 * n + o) ((G_ j) + (500 + if n < 3 then 9 + n else 15) + 1) v := by
  obtain ⟨x, i, i0, s0, a, m, w, N, D, hpl, hx, ho, hw', rfl⟩ := W.st_ev hX h
  have hU := W.world_at (by rw [hx]; rfl) D
  generalize hxe : x.toEntry = xe at hU
  have hpl' : xe.place = _ := hxe ▸ hpl
  have hx' : xe.act = _ := hxe ▸ hx
  have hT := W.st_holds hP hX (o := o) D hc hw' (A := (G_ j) + (500 + if n < 3 then 9 + n else 15)) (by rw [hpl, tau_8 hw ht, ite_eq_right (by split <;> omega)])
  cases hU <;> simp only [Entry.place, Prod.mk.injEq, Act.tcst.injEq, reduceCtorEq] at hpl' hx' <;> first | (cases hx'; done) | omega | skip
  rename_i i' p' g1 g2 g3 g4
  obtain ⟨-, rfl, rfl⟩ := hx'
  obtain rfl : i' = n := by have := hpl'.2.2; split_ifs at this <;> omega
  exact ⟨ho, hT⟩
end Play
end Lachesis.FA4Causal
