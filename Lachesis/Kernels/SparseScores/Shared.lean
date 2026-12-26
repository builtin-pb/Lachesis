import Kernels.SparseScores.Stage
import Kernels.SparseScores.World
import Kernels.SparseScores.ByLoc

/-! # The bytes of the stages, and of the host's memory, are used well -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

section
variable {k : KLaunch} {c w l : Nat} {e : Prop} {y : Entry}

theorem at_ld {o : Nat → Nat} (h : Stands k c w l e y) (ha : y.act = .ld o) : y.ph = 1 ∧ ((w = 14 ∧ ∃ β α g B b, (β = 1 ∨ β = 4) ∧ α < (if β < 3 then 1 else 3) ∧ RdB k c β g B ∧ b < 4 ∧ y.n = B + 6 * α + 1 + b ∧ o = fun q => offK β α (g % 3) + 128 * b + 4 * q) ∨
    (w < 12 ∧ ∃ g < its k c, ∃ b < 64, y.n = 128 * hd k c g + 1 + b ∧ o = fun _ => wtAt (g % 3) + 4 * b)) := by
  cases h <;> try elsewhere ha
  case h0 hw i hi h => unfold H0 at h; rw [ha] at h; obtain ⟨hph, b, hb, hn, ho⟩ := h; exact ⟨hph, .inr ⟨hw, i, hi, b, hb, hn, ho⟩⟩
  case h14 hw i hi h => unfold H14 at h; rw [ha] at h; obtain ⟨hph, b, hb, hn, ho⟩ := h; exact ⟨hph, .inl ⟨hw, 1, 0, i, _, b, .inl rfl, by decide, .inl ⟨by decide, hi, rfl⟩, hb, by omega, by rw [ho]; rfl⟩⟩
  case s14 hw i j hi hj h => unfold S14 at h; rw [ha] at h; obtain ⟨hph, a, ha3, b, hb, hn, ho⟩ := h; exact ⟨hph, .inl ⟨hw, 4, a, j, _, b, .inr rfl, by simpa using ha3, .inr ⟨by decide, i, hi, hj, rfl⟩, hb, by omega, by rw [ho]; rfl⟩⟩
theorem at_stv {o : Nat → Nat} (h : Stands k c w l e y) (ha : y.act = .stv o) : y.ph = 1 ∧ w = 14 ∧ ∃ β α g B, (β = 1 ∨ β = 4) ∧ α < (if β < 3 then 1 else 3) ∧ RdB k c β g B ∧ y.n = B + 6 * α + 6 ∧ o = fun q => offK β α (g % 3) + 16 * q := by
  cases h <;> try elsewhere ha
  case h14 hw i hi h => unfold H14 at h; rw [ha] at h; obtain ⟨hph, hn, ho⟩ := h; exact ⟨hph, hw, 1, 0, i, _, .inl rfl, by decide, .inl ⟨by decide, hi, rfl⟩, by omega, by rw [ho]; rfl⟩
  case s14 hw i j hi hj h => unfold S14 at h; rw [ha] at h; obtain ⟨hph, a, ha3, hn, ho⟩ := h; exact ⟨hph, hw, 4, a, j, _, .inr rfl, by simpa using ha3, .inr ⟨by decide, i, hi, hj, rfl⟩, by omega, by rw [ho]; rfl⟩
theorem at_load {n o o' : Nat} (h : Stands k c w l e y) (ha : y.act = .load n o o') : e ∧ y.ph = 1 ∧ ∃ β α g B, β < 5 ∧ α < (if β < 3 then 1 else 3) ∧ RdB k c β g B ∧ w = (if β = 3 then 13 else 12) ∧ y.n = B + fslot β α ∧ n = lenK β ∧ o = offK β α (g % 3) := by
  cases h <;> try elsewhere ha
  case h12 hw i hi h =>
    unfold H12 at h; rw [ha] at h; obtain ⟨hph, he, ⟨hn, rfl, rfl, -⟩ | ⟨hn, rfl, rfl, -⟩ | ⟨hn, rfl, rfl, -⟩⟩ := h
    · exact ⟨he, hph, 1, 0, i, _, by decide, by decide, .inl ⟨by decide, hi, rfl⟩, hw, hn, rfl, rfl⟩
    · exact ⟨he, hph, 0, 0, i, _, by decide, by decide, .inl ⟨by decide, hi, rfl⟩, hw, hn, rfl, rfl⟩
    · exact ⟨he, hph, 2, 0, i, _, by decide, by decide, .inl ⟨by decide, hi, rfl⟩, hw, hn, rfl, rfl⟩
  case s12 hw i j hi hj h =>
    unfold S12 at h; rw [ha] at h; obtain ⟨hph, he, rfl, -, a, ha3, hn, rfl⟩ := h
    exact ⟨he, hph, 4, a, j, _, by decide, by simpa using ha3, .inr ⟨by decide, i, hi, hj, rfl⟩, hw, by simp only [fslot]; simpa [Nat.add_assoc] using hn, rfl, rfl⟩
  case s13 hw i j hi hj h =>
    unfold S13 at h; rw [ha] at h; obtain ⟨hph, he, rfl, -, a, ha3, hn, rfl⟩ := h
    exact ⟨he, hph, 3, a, j, _, by decide, by simpa using ha3, .inr ⟨by decide, i, hi, hj, rfl⟩, hw, by simp only [fslot]; simpa [Nat.add_assoc] using hn, rfl, rfl⟩
theorem at_cp {o col : Nat} (h : Stands k c w l e y) (ha : y.act = .cp o col) : w = 15 ∧ e ∧ y.ph = 1 ∧ ((∃ g < its k c, 0 < sp k c g ∧ y.n = 128 * hd k c g + 2 ∧ o = sfqAt (g % 3) ∧ col = 384 + 4 * (g % 3)) ∨
    ∃ i < its k c, ∃ j, Of k c i j ∧ ∃ a < 3, y.n = 128 * sj i j + 3 + a ∧ o = sfkAt (j % 3) + 512 * a ∧ col = 396 + 12 * (j % 3) + 4 * a) := by
  cases h <;> try elsewhere ha
  case h15 hw he i hi h => unfold H15 at h; rw [ha] at h; exact ⟨hw, he, h.1, .inl ⟨i, hi, h.2⟩⟩
  case s15 hw he i j hi hj h => unfold S15 at h; rw [ha] at h; exact ⟨hw, he, h.1, .inr ⟨i, hi, j, hj, h.2⟩⟩
theorem at_mma {sq sk g : Nat} {acc : Bool} (h : Stands k c w l e y) (ha : y.act = .mma sq sk g acc) : w = 15 ∧ e ∧ y.ph = 1 ∧ ∃ i < its k c, ∃ j, Of k c i j ∧ sq = i % 3 ∧ sk = j % 3 ∧ g < 3 ∧ ∃ b < 4, y.n = 128 * sj i j + 10 * g + 6 + b ∧ acc = decide (b ≠ 0) := by
  cases h <;> try elsewhere ha
  case s15 hw he i j hi hj h => unfold S15 at h; rw [ha] at h; exact ⟨hw, he, h.1, i, hi, j, hj, h.2⟩
theorem at_tcld {p A : Nat} (h : Stands k c w l e y) (ha : y.act = .tcld p A) : w < 12 ∧ y.ph = 1 ∧ ∃ i < its k c, ∃ j, Of k c i j ∧ ∃ a < 8, y.n = 128 * sj i j + 2 + 2 * a + a / 4 ∧ A = 128 * (w / 4) + 16 * a := by
  cases h <;> try elsewhere ha
  case s0 hw i j hi hj h => unfold S0 at h; rw [ha] at h; exact ⟨hw, h.1, i, hi, j, hj, h.2⟩
theorem at_put {x : Nat} (h : Stands k c w l e y) (ha : y.act = .put x) : w < 12 ∧ y.ph = 1 ∧ ∃ i < its k c, ∃ j, Of k c i j ∧ ∃ h < 2, y.n = 128 * sj i j + 10 + 12 * h ∧ first k (rowOf k (c + 148 * i) h) ≤ keyOf k c w l i j ∧ keyOf k c w l i j < last k (rowOf k (c + 148 * i) h) ∧ x = cellOf k c w l i j h := by
  cases h <;> try elsewhere ha
  case s0 hw i j hi hj h => unfold S0 at h; rw [ha] at h; exact ⟨hw, h.1, i, hi, j, hj, h.2⟩
theorem at_alloc {p : Nat} (h : Stands k c w l e y) (ha : y.act = .alloc p) : w = 14 ∧ y.ph = 0 ∧ y.n = 51 := by
  cases h <;> try elsewhere ha
  case start h => unfold BS at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩
theorem at_free {p : Nat} (h : Stands k c w l e y) (ha : y.act = .dealloc p) : w = 0 ∧ y.ph = 2 ∧ y.n = 1 := by
  cases h <;> try elsewhere ha
  case fin h => unfold BF at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩
theorem at_ptr (h : Stands k c w l e y) (ha : y.act = .ptr) : (w = 14 ∨ w = 15) ∧ y.ph = 0 ∧ y.n = 54 := by
  cases h <;> try elsewhere ha
  case start h => unfold BS at h; rw [ha] at h; exact ⟨h.2.1, h.1, h.2.2⟩
end

/-- A byte of the host's is a number, or was never written. -/
theorem init_host (k : KLaunch) (d : KDecoded) {l : Loc} (h : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j) : (∃ n, k.init d l = .num n) ∨ k.init d l = .leftover := by
  rcases h with ⟨i, o, rfl⟩ | ⟨n, j, rfl⟩
  · unfold KLaunch.init Loc.init; dsimp only; split <;> simp
  · unfold KLaunch.init Loc.init; dsimp only; split <;> [simp; (split <;> simp)]

theorem out_fixed {k : KLaunch} {d : KDecoded} (h : Setup k d) {l : Loc} (h1 : OutByte k l) (h2 : Fixed k l) : False := by
  obtain ⟨j, hj, hl⟩ := h1
  rcases h2 with ⟨v, -, j', -, rfl⟩ | ⟨x, hx, j', hj', hl'⟩
  · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte hl; cases h
  · have := KLaunch.allocLoc_inj hl hl'
    have := h.host.apart x (by rcases hx with rfl | rfl <;> decide); unfold Apart at this; omega

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c c' o m n p g g' κ κ' B β α : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem init_val (hi : H.IsInit e) (hl : H.In e l) : H.wv e = k.init d l := by
  obtain ⟨z, v, hz⟩ := hi
  obtain rfl : l = z := by simpa [Exec.In, Exec.fp, hz] using hl
  rw [Exec.wv, hz, W.he.initial_value hz]; rfl

theorem index_eq {rc : Rec} (hs : Seen k d runs P ts t i x rc) (h1 : H.ev e = .own t (t, i) k' y) (h2 : H.ev e' = .own t (t, i) k' y') : ∃ j j' : Nat, (rc.own[k']?).bind (·[j]?) = some y ∧ (rc.own[k']?).bind (·[j']?) = some y' ∧ (j = j' → e = e') := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  obtain ⟨n, j, a, b, c⟩ := Prog.own_name hn h1
  obtain ⟨n', j', a', b', c'⟩ := Prog.own_name hn h2
  cases a; cases a'
  simp only [ownAt, W.in_runs hs.rec_, Option.bind_some] at c c'
  exact ⟨j, j', c, c', fun h => inj (b.trans (h ▸ b'.symm))⟩

omit W in
/-- The asynchronous operation is its action's. -/
theorem Work.op {rc : Rec} {u j : Nat} {c : AsyncOp} {b : Access Loc Nat .unit} {b' : Access Loc E .unit} (h : Work k d runs P ts H t i x rc e i0 u j c b b') : x.act.op = some c := by
  have hd := h.seen.is
  have hown := h.own
  have ha := h.acc
  unfold Is at hd
  generalize x.act = a at hd ha
  cases ha <;> cases hd
  all_goals
    first
      | (simp [met] at hown; exact congrArg some hown)
      | (have := List.mem_of_getElem? hown; simp at this; exact congrArg some this.2.symm)

/-! ## The host's memory -/

/-- Event `e` stores a score at byte `l`: the lane's, of split `j` of task `g`, for half `h` of its rows. -/
structure Puts (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (e : E) (t : Thread k) (x : Entry) (i g j h : Nat) : Prop where
  do_ : ∃ fp v, Do k d runs P ts H t x i 0 (.acc ⟨fp, .write .weak v⟩) e
  warp : wp t < 12
  act_ : x.act = .put (cellOf k t.1 (wp t) (ln t) g j h)
  place : x.ph = 1 ∧ x.n = 128 * sj g j + 10 + 12 * h
  task : g < its k t.1 ∧ Of k t.1 g j ∧ h < 2
  key : first k (rowOf k (t.1 + 148 * g) h) ≤ keyOf k t.1 (wp t) (ln t) g j ∧ keyOf k t.1 (wp t) (ln t) g j < last k (rowOf k (t.1 + 148 * g) h)
  at_ : ∃ b < 2, k.allocLoc 1 (cellOf k t.1 (wp t) (ln t) g j h + b) = some l

/-- **What an access of the host's memory is.** -/
theorem heap_at (hi : ¬H.IsInit e) (hl : H.In e l) (hk : (∃ i o, l = .heap i o) ∨ ∃ n j, l = .byte n none j) : (¬H.Writes e ∧ H.Data e ∧ (Fixed k l ∨ ¬OutByte k l)) ∨ ∃ t x i g j h, Puts k d runs P ts H l e t x i g j h := by
  have nsm {c o : Nat} (h : l = sm c o) : False := by rw [sm_eq] at h; rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  have ncell {c r q : Nat} (h : l = .cell c r q) : False := by rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  have nb {c o n : Nat} (h : l ∈ by_ c o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact nsm h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨⟨v, hv⟩, -, h⟩ | ⟨_, -, -, _, h⟩
      · generalize hx : x.act = a at ha
        cases ha
        case put x0 v0 g hg =>
          right
          obtain ⟨hw, hph, g1, hg1, j1, hj1, h, hh, hn, h1, h2, rfl⟩ := at_put (W.st hs) hx
          obtain ⟨b, hb, h3, -⟩ := put_heap hg hl'
          exact ⟨t, x, i, g1, j1, h, ⟨_, _, ⟨_, hs⟩, hev⟩, hw, hx, ⟨hph, hn⟩, ⟨hg1, hj1, hh⟩, ⟨h1, h2⟩, b, hb, h3⟩
        case cells | freeCells => obtain ⟨_, _, _, _, h⟩ := mem_cells.1 hl'; exact (ncell h).elim
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl').elim
        all_goals (rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [List.mem_singleton.1 hl'] at h' <;> cases h')
      · obtain ⟨fp, op⟩ := b
        simp only at hv; subst hv
        exact .inl ⟨by simp [Exec.Writes, acc?, hev, Op.writes], .read hev, .inl (h _ hl')⟩
      · subst h; rw [List.mem_singleton.1 hl'] at hk; rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
    | meet l' o ins =>
      exfalso
      obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (W.later t).choose_spec).2 l' o ins (by
        obtain ⟨r, j, hr, hj, -⟩ := W.own hev
        exact Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := k1) (j := j) (by simp [ownAt, hr, hj]))
      rw [List.mem_singleton.1 hl', h] at hk; rcases hk with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
    · have hread := hw.read
      have hfp := hw.fp
      rw [hw.fp] at hl'
      have ha := hw.acc
      obtain ⟨fp', op'⟩ := b
      simp only at hfp; subst hfp
      generalize hx : x.act = a at ha
      rcases ha.place hl' with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact (nsm h).elim
      · exact (ncell h).elim
      cases ha
      case loadS hs =>
        have h5 := hread _ _ _ rfl
        simp only at h5; subst h5
        exact .inl ⟨by simp [Exec.Writes, acc?, hev, Op.writes], .unit_read hev, .inr (hs _ hl').2⟩
      case tcld hq => rw [List.mem_singleton.1 hl'] at h; unfold rowCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; cases h
      case loadW hg => exact (nb (hg _ hl')).elim
      case loadZ hg _ => exact (nb (hg _ hl')).elim
      case loadE | commit => exact (nb hl').elim
      case cpS hn hs hq => exact (nb (hs _ hl')).elim
      case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; exact (ncell h.symm).elim
      case mma hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
        have cell (h : l ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; exact ncell h
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op, v, hopr, hne, h⟩ := hrs _ hj
          rcases h with ⟨rfl, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
          · obtain ⟨o, h6, h'⟩ := h _ hl'; exact (nsm h6).elim
          · exact (cell ((h _).1 hl')).elim
          · rcases h with h | h <;> rw [h] at hl'
            · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; exact (ncell h.symm).elim
            · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; exact (ncell h.symm).elim
        · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
    · rw [h] at hl'; exact (ncell (List.mem_singleton.1 hl')).elim

theorem key_lt (hk : first k (rowOf k (c + 148 * g) n) ≤ keyOf k c p o g j ∧ keyOf k c p o g j < last k (rowOf k (c + 148 * g) n)) : keyOf k c p o g j - first k (rowOf k (c + 148 * g) n) < SparseScores.line k := by
  have hr : rowOf k (c + 148 * g) n < rows k := by have := W.set.host.rows.1; unfold rowOf; omega
  have := W.set.host.spans _ hr; omega

/-- A score's place is in the output. -/
theorem Puts.out {h : Nat} (hp : Puts k d runs P ts H l e t x i g j h) : OutByte k l := by
  obtain ⟨b, hb, hl⟩ := hp.at_
  have h1 := W.key_lt hp.key
  have h2 : t.1.val + 148 * g < pairs k := by have := hp.task.1; unfold its at this; omega
  have h3 : 2 * (t.1.val + 148 * g) + h + 1 ≤ 2 * pairs k := by have := hp.task.2.2; omega
  have h4 : (2 * (t.1.val + 148 * g) + h + 1) * SparseScores.line k ≤ 2 * pairs k * SparseScores.line k := Nat.mul_le_mul_right _ h3
  rw [Nat.add_mul, Nat.one_mul] at h4
  refine ⟨2 * ((2 * (t.1.val + 148 * g) + h) * SparseScores.line k + (keyOf k t.1 (wp t) (ln t) g j - first k (rowOf k (t.1 + 148 * g) h))) + b, ?_, by rw [← hl]; unfold cellOf; congr 1; omega⟩
  change _ < 2 * (SparseScores.line k * (2 * pairs k))
  rw [Nat.mul_comm (SparseScores.line k)]; omega

/-- A byte of the host's that is not the output's is read from what the host gave, or left. -/
theorem given_fed (hk : ∃ i o, l = .heap i o) (ho : ¬OutByte k l) : H.FedAt' l := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  intro r w hr hi hobj hl hw hl'
  left
  by_cases h : H.IsInit w
  · rw [W.init_val h hl']
    refine (init_host k d (.inl hk)).imp_right fun h => ⟨h, ?_⟩
    obtain ⟨_, _, rfl⟩ := hk; rw [hsp]; exact ⟨nofun, nofun⟩
  · rcases W.heap_at h hl' (.inl hk) with h | ⟨_, _, _, _, _, _, h⟩
    · exact (h.1 hw).elim
    · exact (ho (Puts.out W h)).elim

/-- **No two stores write one byte of the output.** -/
theorem Puts.one {t' : Thread k} {h h' : Nat} (hp : Puts k d runs P ts H l a t x i g j h) (hp' : Puts k d runs P ts H l b t' x' i' g' j' h') : a = b := by
  obtain ⟨b1, hb1, hl⟩ := hp.at_; obtain ⟨b2, hb2, hl'⟩ := hp'.at_
  have e1 := KLaunch.allocLoc_inj hl hl'
  have h1 := W.key_lt hp.key; have h1' := W.key_lt hp'.key
  unfold cellOf at e1
  have hh := hp.task.2.2; have hh' := hp'.task.2.2
  have c1 := W.set.cta t; have c2 := W.set.cta t'
  generalize hK : keyOf k t.1 (wp t) (ln t) g j = K at *
  generalize hK' : keyOf k t'.1 (wp t') (ln t') g' j' = K' at *
  have e2 : (2 * (t.1.val + 148 * g) + h) * SparseScores.line k + (K - first k (rowOf k (t.1 + 148 * g) h)) = (2 * (t'.1.val + 148 * g') + h') * SparseScores.line k + (K' - first k (rowOf k (t'.1 + 148 * g') h')) := by omega
  have e3 : 2 * (t.1.val + 148 * g) + h = 2 * (t'.1.val + 148 * g') + h' := by
    have h0 : 0 < SparseScores.line k := W.set.host.line.1
    have := congrArg (· / SparseScores.line k) e2
    simp only [Nat.mul_comm _ (SparseScores.line k), Nat.mul_add_div h0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1', Nat.add_zero] at this
    exact this
  obtain rfl : h = h' := by omega
  have e4 : t.1.val = t'.1.val := by omega
  obtain rfl : g = g' := by omega
  rw [e4] at e2 hK
  have k1 := hp.key; have k2 := hp'.key
  rw [hK'] at k2
  have k3 : first k (rowOf k (t'.1 + 148 * g) h) ≤ K := by rw [← hK, ← e4]; exact k1.1
  obtain rfl : K = K' := by have := k2.1; omega
  have w1 := hp.warp; have w2 := hp'.warp
  have l1 : ln t < 32 := Nat.mod_lt _ (by decide); have l2 : ln t' < 32 := Nat.mod_lt _ (by decide)
  have o1 := hp.task.2.1; have o2 := hp'.task.2.1
  rw [e4] at o1
  unfold keyOf at hK hK'
  unfold Of at o1 o2
  obtain ⟨rfl, e5⟩ : j = j' ∧ 32 * wp t + ln t = 32 * wp t' + ln t' := by omega
  have e6 : t = t' := thr_ext e4 (by omega) (by omega)
  subst e6
  obtain ⟨fp, v, ⟨rc, hs⟩, hev⟩ := hp.do_; obtain ⟨fp', v', ⟨rc', hs'⟩, hev'⟩ := hp'.do_
  obtain ⟨rfl, rfl, rfl⟩ := W.once hs hs' (by unfold Entry.key; rw [hp.place.1, hp'.place.1, hp.place.2, hp'.place.2])
  obtain ⟨j1, j2, b1, b2, b3⟩ := W.index_eq hs hev hev'
  refine b3 ?_
  have hd := hs.is; unfold Is at hd; rw [hp.act_] at hd
  cases hd
  rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at b1 b2 ⊢
end Play
end Lachesis.SparseScores.Pf
