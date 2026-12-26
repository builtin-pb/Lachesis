import Kernels.MoeGemmSecond.Buffers

/-! # Where each action stands, and what an access of shared memory is -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

/-- Closes the places where an action does not stand. -/
macro "elsewhere" ha:ident : tactic => `(tactic| first
  | (rename_i h; unfold B0 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold B1 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold B2 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold B3 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold BS at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold BF at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; rw [h] at $ha:ident; cases $ha:ident))

section
variable {k : KLaunch} {c w : Nat} {e : Prop} {y : Entry}

theorem at_mat {p : Nat} {o : Nat → Nat} (h : Stands k c w e y) (ha : y.act = .stmat p o) : 3 < w ∧ y.ph = 1 ∧ ∃ r < 8 * its k c, ∃ b < 2, y.n = 64 * r + 8 + 6 * b ∧ o = fun l => 4096 * (r % 2) + 1024 * b + rowAt w l := by
  cases h <;> try elsewhere ha
  case s3 hw r hr h =>
    unfold B3 at h; rw [ha] at h
    rcases h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨hw, h1, r, hr, 0, by decide, by omega, by rw [h3]; funext l; rw [show r % 8 % 2 = r % 2 by omega, Nat.mul_zero, Nat.add_zero]⟩
    · exact ⟨hw, h1, r, hr, 1, by decide, by omega, by rw [h3]; funext l; rw [show r % 8 % 2 = r % 2 by omega]⟩
theorem stFps_get {c l j : Nat} {o : Nat → Nat} (hj : j < 8) : (stFps c l o)[j]? = some (by_ c (o (8 * (j / 2) + 2 * (l % 4) + j % 2) + 2 * (l / 4)) 2) := by
  interval_cases j <;> rfl
theorem at_ld {o : Nat → Nat} (h : Stands k c w e y) (ha : y.act = .ld o) : w = 2 ∧ y.ph = 1 ∧ ∃ g < 16 * its k c, g % 4 = 0 ∧ ∃ β, (β = 2 ∨ β = 3) ∧ ∃ j < 4, y.n = 64 * g + (6 * β - 11) + j ∧ o = fun q => offB β (g % 8) + 128 * j + 4 * q := by
  cases h <;> try elsewhere ha
  case s2 hw g hg h =>
    unfold B2 at h; rw [ha] at h
    rcases h with ⟨h1, h4, ⟨j, hj, h2, h3⟩ | ⟨j, hj, h2, h3⟩⟩
    · exact ⟨hw, h1, g, hg, h4, 2, .inl rfl, j, hj, by omega, h3⟩
    · exact ⟨hw, h1, g, hg, h4, 3, .inr rfl, j, hj, by omega, h3⟩
theorem at_stv {o : Nat → Nat} (h : Stands k c w e y) (ha : y.act = .stv o) : w = 2 ∧ y.ph = 1 ∧ ∃ g < 16 * its k c, g % 4 = 0 ∧ ∃ β, (β = 2 ∨ β = 3) ∧ y.n = 64 * g + 6 * (β - 1) ∧ o = fun q => offB β (g % 8) + 16 * q := by
  cases h <;> try elsewhere ha
  case s2 hw g hg h =>
    unfold B2 at h; rw [ha] at h
    rcases h with ⟨h1, h4, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨hw, h1, g, hg, h4, 2, .inl rfl, by omega, h3⟩
    · exact ⟨hw, h1, g, hg, h4, 3, .inr rfl, by omega, h3⟩
theorem at_load {n o c' o' : Nat} {f : Mat × Nat × Nat} (h : Stands k c w e y) (ha : y.act = .load n o c' o' f) : w = 0 ∧ e ∧ y.ph = 1 ∧ ∃ g < 16 * its k c, ∃ β, (β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) ∧ y.n = 64 * g + β ∧ (β ≤ 3 → g % 4 = 0) ∧ n = lenB β ∧ o = offB β (g % 8) := by
  cases h <;> try elsewhere ha
  case s0 hw he g hg h =>
    unfold B0 at h; rw [ha] at h
    rcases h with ⟨h1, ⟨h2, h4, h3, h5, -⟩ | ⟨h2, h4, h3, h5, -⟩ | ⟨h2, h3, h5, -⟩ | ⟨h2, h3, h5, -⟩⟩
    · exact ⟨hw, he, h1, g, hg, 2, by omega, by omega, fun _ => h4, h3, h5⟩
    · exact ⟨hw, he, h1, g, hg, 3, by omega, by omega, fun _ => h4, h3, h5⟩
    · exact ⟨hw, he, h1, g, hg, 5, by omega, by omega, by omega, h3, h5⟩
    · exact ⟨hw, he, h1, g, hg, 6, by omega, by omega, by omega, h3, h5⟩
theorem at_cp {o col : Nat} (h : Stands k c w e y) (ha : y.act = .cp o col) : w = 1 ∧ c % 2 = 0 ∧ e ∧ y.ph = 1 ∧ ∃ g < 16 * its k c, g % 4 = 0 ∧ ∃ β, (β = 2 ∨ β = 3) ∧ y.n = 64 * g + 6 + β ∧ o = offB β (g % 8) ∧ col = 248 + 4 * β := by
  cases h <;> try elsewhere ha
  case s1 hw hc g hg h =>
    unfold B1 at h; rw [ha] at h
    rcases h with ⟨h1, he, h4, ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩⟩
    · exact ⟨hw, hc, he, h1, g, hg, h4, 2, by omega, by omega, h3, h5⟩
    · exact ⟨hw, hc, he, h1, g, hg, h4, 3, by omega, by omega, h3, h5⟩
theorem at_mma {s a q0 : Nat} {acc : Bool} (h : Stands k c w e y) (ha : y.act = .mma s a acc q0) : w = 1 ∧ c % 2 = 0 ∧ e ∧ y.ph = 1 ∧ ∃ g < 16 * its k c, s = g % 8 ∧ a = g / 16 % 2 ∧ ∃ j < 4, y.n = 64 * g + 12 + j ∧ (acc = false ↔ j = 0 ∧ g % 16 = 0) := by
  cases h <;> try elsewhere ha
  case s1 hw hc g hg h =>
    unfold B1 at h; rw [ha] at h
    rcases h with ⟨h1, he, h4, h5, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨hw, hc, he, h1, g, hg, h4, h5, 0, by omega, by omega, by rw [h3]; simp⟩
    · exact ⟨hw, hc, he, h1, g, hg, h4, h5, y.n - (64 * g + 12), by omega, by omega, by rw [h3]; simp; omega⟩
theorem at_commit {o : Nat} (h : Stands k c w e y) (ha : y.act = .commit o) : w = 1 ∧ c % 2 = 0 ∧ e ∧ y.ph = 1 ∧ ∃ g < 16 * its k c, (y.n = 64 * g + 18 ∧ o = emptyAt (g % 8)) ∨ (y.n = 64 * g + 20 ∧ g % 16 = 15 ∧ o = tfullAt (g / 16 % 2)) := by
  cases h <;> try elsewhere ha
  case s1 hw hc g hg h => unfold B1 at h; rw [ha] at h; exact ⟨hw, hc, h.2.1, h.1, g, hg, h.2.2⟩
theorem at_store {o X Y : Nat} (h : Stands k c w e y) (ha : y.act = .store o X Y) : w = 4 ∧ e ∧ y.ph = 1 ∧ ∃ r < 8 * its k c, ∃ b < 2, y.n = 64 * r + 18 + b ∧ o = 4096 * (r % 2) + 2048 * b ∧ X = tileX k (c + 148 * (r / 8)) + 64 * b ∧ Y = tileY k (c + 148 * (r / 8)) + 16 * (r % 8) := by
  cases h <;> try elsewhere ha
  case s3 hw r hr h =>
    unfold B3 at h; rw [ha] at h
    rcases h with ⟨h1, h4, he, ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩, h6⟩
    · exact ⟨h4, he, h1, r, hr, 0, by omega, by omega, by omega, by omega, h6⟩
    · exact ⟨h4, he, h1, r, hr, 1, by omega, by omega, by omega, by omega, h6⟩
theorem at_tcld {p A : Nat} (h : Stands k c w e y) (ha : y.act = .tcld p A) : 3 < w ∧ y.ph = 1 ∧ ∃ r < 8 * its k c, ∃ b < 2, ∃ h < 2, y.n = 64 * r + 5 + b + 4 * h ∧ A = (w - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8 * h + 2 ^ 20 * b := by
  cases h <;> try elsewhere ha
  case s3 hw r hr h =>
    unfold B3 at h; rw [ha] at h
    rcases h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨hw, h1, r, hr, 0, by omega, 0, by omega, by omega, by rw [h3]; ring⟩
    · exact ⟨hw, h1, r, hr, 1, by omega, 0, by omega, by omega, by rw [h3]; ring⟩
    · exact ⟨hw, h1, r, hr, 0, by omega, 1, by omega, by omega, by rw [h3]; ring⟩
    · exact ⟨hw, h1, r, hr, 1, by omega, 1, by omega, by omega, by rw [h3]; ring⟩
theorem at_alloc {p : Nat} (h : Stands k c w e y) (ha : y.act = .alloc p) : w = 2 ∧ y.ph = 0 ∧ y.n = 3 := by
  cases h <;> try elsewhere ha
  case start h => unfold BS at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩
theorem at_free {p : Nat} (h : Stands k c w e y) (ha : y.act = .dealloc p) : w = 0 ∧ y.ph = 2 ∧ y.n = 2 := by
  cases h <;> try elsewhere ha
  case fin h => unfold BF at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩
theorem at_ptr (h : Stands k c w e y) (ha : y.act = .ptr) : 3 < w ∧ y.ph = 0 ∧ y.n = 60 := by
  cases h <;> try elsewhere ha
  case ptr hw h => subst h; exact ⟨hw, rfl, rfl⟩
end

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g κ κ' : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

omit W in
/-- The asynchronous operation is its action's. -/
theorem Work.op {rc : Rec} {u j : Nat} {c : AsyncOp} {b : Access Loc Nat .unit} {b' : Access Loc E .unit} (h : Work k d runs P ts H t i x rc e i0 u j c b b') : x.act.op = some c := by
  have hd := h.seen.is
  have hown := h.own
  have ha := h.acc
  unfold Is at hd
  generalize x.act = a at hd ha
  cases ha <;> cases hd
  case tcld => simp [met] at hown; exact congrArg some hown
  all_goals
    first
      | (simp at hown; exact congrArg some hown)
      | (rcases u with _ | _ | u <;> simp at hown <;> exact congrArg some hown)
      | (have := List.mem_of_getElem? hown; simp at this; exact congrArg some this.2.symm)

/-- **What an access of a block's shared bytes is**, but for the barriers and the pointer: a use of a store buffer, or of a stage's bytes. -/
theorem shared_at (hp : p < 212992) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : c < 148 ∧ ((p < 8192 ∧ ∃ r < 8 * its k c, ∃ κ < 2, Buf k d runs P ts H c r p κ e) ∨ ∃ g < 16 * its k c, ∃ β, (β = 2 ∨ β = 3 ∨ β = 5 ∨ β = 6) ∧ ∃ κ < 4, Stg k d runs P ts H c g β κ e ∧ Rg β (g % 8) p) := by
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        have hst := stands _ _ _ _ hs.mem
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        have hct := W.set.cta t
        unfold Off at ho
        generalize hx : x.act = a at ha ho
        cases ha
        case mat q o fp n hf =>
          obtain ⟨hw, h1, r1, hr, b1, hb, hn, rfl⟩ := at_mat hst hx
          have hd := hs.is
          unfold Is at hd; rw [hx] at hd
          have hj0 := hj
          cases hd with
          | @stmat _ _ _ vs hv =>
            simp only [met, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
            obtain ⟨⟨fp', v'⟩, hz, he⟩ := hj
            have hj8 : j < 8 := by
              have := (List.getElem?_eq_some_iff.1 hz).1
              rw [List.length_zip, hv] at this; omega
            have hfp := (List.getElem?_zip_eq_some.1 hz).1
            rw [stFps_get hj8] at hfp
            simp only [Option.some.injEq] at hfp
            obtain ⟨rfl, rfl⟩ : fp' = fp ∧ v' = n := by simpa using he
            have e0 : 4096 * (r1 % 2) + 1024 * b1 + rowAt (wp t) (8 * (j / 2) + 2 * (ln t % 4) + j % 2) + 2 * (ln t / 4) = 4096 * (r1 % 2) + cellAt (wp t) (ln t) b1 j := by unfold cellAt; omega
            rw [e0] at hfp; subst hfp
            obtain ⟨rfl, h2, h3⟩ := sm_by hl'
            have h4 := rowAt_le (w := wp t) (q := 8 * (j / 2) + 2 * (ln t % 4) + j % 2) (by omega)
            exact ⟨hct, .inl ⟨by unfold cellAt at h3; omega, r1, hr, 0, by decide, .mat ⟨⟨_, hs⟩, hev⟩ hs hj0 rfl hw ⟨h1, hn⟩ ⟨hb, hj8⟩ ⟨h2, h3⟩⟩⟩
        case ld o v =>
          obtain ⟨rfl, h1, h2⟩ := sm_by hl'
          obtain ⟨hw, h3, g, hg, h4, β, hβ, j1, hj1, hn, rfl⟩ := at_ld hst hx
          refine ⟨hct, .inr ⟨g, hg, β, by omega, 1, by decide, .load ⟨⟨_, hs⟩, hev⟩ rfl hw hβ ⟨h3, j1, hj1, hn⟩ h4, Nat.mod_lt _ (by decide), by omega, ?_, ?_⟩⟩
          · simp only at h1; omega
          · simp only at h2; unfold lenB; rw [ite_eq_left (by omega)]; omega
        case stv o i1 n hi1 =>
          obtain ⟨rfl, h1, h2⟩ := sm_by hl'
          obtain ⟨hw, h3, g, hg, h4, β, hβ, hn, rfl⟩ := at_stv hst hx
          refine ⟨hct, .inr ⟨g, hg, β, by omega, 2, by decide, .turn ⟨⟨_, hs⟩, hev⟩ rfl hw hβ ⟨h3, hn⟩ h4 ⟨i1, hi1, rfl⟩, Nat.mod_lt _ (by decide), by omega, ?_, ?_⟩⟩
          · simp only at h1; omega
          · simp only at h2; unfold lenB; rw [ite_eq_left (by omega)]; omega
        case init o cnt n hn => 
          obtain ⟨-, h1, h2⟩ := sm_by hl'
          have := (show ∀ p ∈ inits, 212992 ≤ p.1 from by decide) _ ho; simp only at this; omega
        case test | wait | arrive => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
        case ptr | ptrPut => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold ptrAt at h1; omega
        case cells => exact ((List.mem_append.1 hl').elim sm_cells sm_cells).elim
        case freeCells => exact (sm_cells hl').elim
        all_goals have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      · rcases (h _ hl').kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [sm_eq] at h <;> cases h
      · subst h; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
    | meet l o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      simp only [Ev.fp, List.mem_singleton] at hl'
      rw [← hl', sm_eq] at h; cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · have hop := hw.op
      have hread := hw.read
      have hcopy := hw.copy
      have hfp := hw.fp
      rw [hw.fp] at hl'
      have ho := W.off hw.seen
      have hst := stands _ _ _ _ hw.seen.mem
      have hct := W.set.cta t
      unfold Off at ho
      have ha := hw.acc
      have D : Doo t x i 0 (.issue c1) i0 := ⟨⟨_, hw.seen⟩, hw.issue⟩
      obtain ⟨fp', op'⟩ := b
      simp only at hfp; subst hfp
      generalize hx : x.act = a at ha ho hop
      cases ha
      case tcld hq => unfold ldCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
      case loadS hs => obtain ⟨_, _, h⟩ := (hs.2 _ hl').heap; rw [sm_eq] at h; cases h
      case loadW n o c' o' hg =>
        obtain ⟨rfl, h1, h2⟩ := sm_by ((hg _).1 hl')
        obtain ⟨hw0, he, hph, g, hg', β, hβ, hn, h4, rfl, rfl⟩ := at_load hst hx
        obtain ⟨e1, h5, -⟩ := hcopy _ rfl
        simp only at h5; subst h5
        cases hop
        exact ⟨hct, .inr ⟨g, hg', β, hβ, 0, by decide, .copy D rfl hw0 he ⟨hph, hn⟩ h4 hev hg, Nat.mod_lt _ (by decide), hβ, h1, h2⟩⟩
      case loadE => obtain ⟨-, h1, h2⟩ := sm_by hl'; have := ho.2.2.1; unfold Bar at this; omega
      case storeS o X Y v hs =>
        obtain ⟨rfl, h1, h2⟩ := sm_by ((hs _).1 hl')
        obtain ⟨hw4, he, hph, r1, hr, b1, hb, hn, rfl, -, -⟩ := at_store hst hx
        have h5 := hread _ _ _ rfl
        simp only at h5; subst h5
        cases hop
        exact ⟨hct, .inl ⟨by omega, r1, hr, 1, by decide, .send (h := b1) D rfl hw4 he ⟨hph, hn⟩ hev hs ⟨hb, h1, h2⟩⟩⟩
      case storeW hg => obtain ⟨_, _, h⟩ := ((hg _).1 hl').heap; rw [sm_eq] at h; cases h
      case cpS o col h q v hh hq hne hs =>
        obtain ⟨h0, h1, h2⟩ := sm_by (hs _ hl')
        obtain ⟨hw1, hc2, he, hph, g, hg, h4, β, hβ, hn, rfl, -⟩ := at_cp hst hx
        have h5 := hread _ _ _ rfl
        simp only at h5; subst h5
        cases hop
        have hl2 : ld c = t.1.val := by unfold ld at h0 ⊢; omega
        exact ⟨by unfold ld at h0; omega, .inr ⟨g, by rw [W.its_ld (c := c) (o := t.1.val) (by unfold ld at hl2 ⊢; omega)]; exact hg, β, by omega, 3, by decide, .use D ⟨rfl, rfl, rfl⟩ hl2.symm hw1 he ⟨hph, by omega, by omega⟩ (fun _ => h4) hev hne (fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 (hs l hl); exact ⟨p, by rw [h, h0]⟩), Nat.mod_lt _ (by decide), by omega, h1, by unfold lenB; rw [ite_eq_left (by omega)]; omega⟩⟩
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
      case mma s A acc U hh hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
        have cell (h : sm c p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, hopr, hne, h⟩ := hrs _ hj
          rcases h with ⟨rfl, b1, hb1, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'
            obtain ⟨rfl, rfl⟩ := sm_inj h6
            obtain ⟨hw1, hc2, he, hph, g, hg, rfl, rfl, j1, hj1, hn, -⟩ := at_mma hst hx
            have h5 := hread _ _ _ hopr
            simp only at h5; subst h5
            cases hop
            have hl2 : ld c = t.1.val := by unfold ld at hb1 ⊢; omega
            have hc148 : c < 148 := by unfold ld at hb1; omega
            have hits : g < 16 * its k c := by rw [W.its_ld (c := c) (o := t.1.val) (by unfold ld at hl2 ⊢; omega)]; exact hg
            have use (β : Nat) (hβ : β = 5 ∨ β = 6) := Stg.use (k := k) (d := d) (runs := runs) (P := P) (ts := ts) (c := c) (g := g) (b := β) D ⟨rfl, rfl, rfl⟩ hl2.symm hw1 he ⟨hph, by omega, by omega⟩ (fun h => by omega) hev hne (fun l hl => by obtain ⟨p, h, -⟩ := h l hl; exact ⟨p, h⟩)
            rcases h' with h' | h'
            · exact ⟨hc148, .inr ⟨g, hits, 5, by omega, 3, by decide, use 5 (.inl rfl), Nat.mod_lt _ (by decide), by omega, h'⟩⟩
            · exact ⟨hc148, .inr ⟨g, hits, 6, by omega, 3, by decide, use 6 (.inr rfl), Nat.mod_lt _ (by decide), by omega, h'⟩⟩
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
      case commit => obtain ⟨-, h1, h2⟩ := sm_by hl'; unfold Bar at ho; omega
    · rw [h] at hl'; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
end Play
end Lachesis.MoeGemmSecond
