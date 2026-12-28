import Kernels.MegaMhc.Coefs
import Kernels.MegaMhc.SumLoads
import Kernels.MegaMhc.Lanes
import Kernels.MegaMhc.Begin

/-! # The warps over a split are as the arithmetic takes them -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
/-- A leg's four stores of sums, each a sum of two numbers. -/
private theorem sums_ok : (Tag.all.all fun t => match t with
    | .postE g _ _ false _ => (List.range 2).all fun n => (List.range 2).all fun b => t.log.storesAt (2 * n + b) (225280 + 512 * n + 256 * g + 32 * b) .sum && (t.log.source (t.log.put (2 * n + b) 1)).any fun (op, _) => decide (op = one .add)
    | .coef .. => (List.range 2).all fun g => (List.range 2).all fun k => t.log.loadsOn (1593 + 4 * g + 2 * k) (225280 + 512 * 1 + 256 * g + 128 * k) .lane
    | .drain _ _ _ false _ => (List.range 2).all fun g => t.log.loadsOn (3649 + 2 * g) (225280 + 512 * 0 + 256 * g) .drain
    | _ => true) = true := by decide +kernel

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (κ : Fin S.launches.length)

theorem at_launch (c w l : Nat) : (W.at_ κ c w l).1 = κ := by
  unfold at_
  split
  · next h => exact (W.thread_at κ h.1 h.2.1 h.2.2).choose_spec.1
  · exact (W.thread_at κ (b := 0) (w := 0) (l := 0) (by omega) (by omega) (by omega)).choose_spec.1
theorem skip_launch {u v : Threads S} (h : v.1 = u.1) : (W.who v).skip = (W.who u).skip := by unfold Who.skip; rw [W.isLate, W.isLate, h]
theorem legOf_same {u v : Threads S} (h : v.1 = u.1) (i : Nat) : W.legOf v i = W.legOf u i := by unfold legOf; rw [W.skip_launch h]

section
variable {W κ} {d : Nat} (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64))
include hd

/-- The split is one of its block's. -/
theorem split_lt {v : Threads S} (h1 : v.1 = κ) (hb : (W.who v).b = d % 148) : d / 148 < (W.who v).splits := by
  subst h1
  unfold Who.splits Who.tiles; rw [W.rows_eq, hb]; omega
theorem last_same {v : Threads S} (h1 : v.1 = κ) (hb : (W.who v).b = d % 148) : (W.who v).last (d / 148) = W.lastAt κ d := by
  obtain ⟨g1, g2, -⟩ := W.at_is κ (c := d % 148) (w := 3) (l := 0) (by omega) (by omega) (by omega)
  unfold lastAt Who.last Who.splits Who.tiles
  rw [W.rows_eq, W.rows_eq, hb, g2, h1, g1]
omit hd in
theorem split_d {v : Threads S} (hb : (W.who v).b = d % 148) (bit : Nat) : ((W.who v).split (d / 148) bit).d = d := by change (W.who v).b + 148 * (d / 148) = d; omega

/-- A lane of Post has its six legs of the split. -/
theorem split_leg {w l i : Nat} (hw : 4 ≤ w ∧ w < 12) (hl : l < 32) (hi : i < 6) :
    ∃ p : Spot, p.d = d ∧ W.tag (W.at_ κ (d % 148) w l) (W.legOf (W.at_ κ (d % 148) w l) (6 * (d / 148) + i)) = some (postTag (w / 4 - 1) (d / 148 % 4) (W.lastAt κ d) (fun _ => W.elAt κ d w) i l, p) ∧
      W.legOf (W.at_ κ (d % 148) w l) (6 * (d / 148) + i) + (W.who (W.at_ κ (d % 148) w l)).skip = 7 + (6 * (d / 148) + i) := by
  obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := w) (l := l) (by omega) (by omega) hl
  have hs := split_lt hd g1 g2
  have hla := last_same hd g1 g2
  have hsd := fun b => split_d (W := W) (d := d) g2 b
  have hel : W.elAt κ d w l = (W.who (W.at_ κ (d % 148) w l)).el := rfl
  generalize W.at_ κ (d % 148) w l = v at *
  have ht : 6 * (d / 148) + i < (W.who v).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  obtain ⟨h1, h2⟩ := W.legOf_tag v ht
  rw [h2]
  have e1 : (6 * (d / 148) + i) % 6 = i := by omega
  have e2 : (6 * (d / 148) + i) / 6 = d / 148 := by omega
  unfold Who.turn postTag
  beta_reduce
  rw [hel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), e1, e2, g3, g4, hla]
  by_cases h0 : i = 0
  · subst h0; exact ⟨_, hsd 0, rfl, h1⟩
  by_cases h5 : i = 5
  · subst h5
    refine ⟨_, hsd (d / 148 / 2 % 2), ?_, h1⟩
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    congr 3
  · refine ⟨_, hsd (d / 148 / 2 % 2), ?_, h1⟩
    rw [ite_eq_right h0, ite_eq_right h5, ite_eq_right h0, ite_eq_right h5, show d / 148 % 4 % 2 = d / 148 % 2 by omega]

theorem coef_leg {l : Nat} (hl : l < 32) :
    ∃ p : Spot, p.d = d ∧ W.tag (W.at_ κ (d % 148) 3 l) (W.legOf (W.at_ κ (d % 148) 3 l) (1 * (d / 148) + 0)) = some (.coef (W.elAt κ d 3 l) (W.lastAt κ d) (d / 148 % 4), p) ∧
      W.legOf (W.at_ κ (d % 148) 3 l) (1 * (d / 148) + 0) + (W.who (W.at_ κ (d % 148) 3 l)).skip = 7 + d / 148 := by
  obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 3) (l := l) (by omega) (by omega) hl
  have hs := split_lt hd g1 g2
  have hla := last_same hd g1 g2
  have hsd := split_d (W := W) (d := d) g2 0
  unfold elAt
  generalize W.at_ κ (d % 148) 3 l = v at *
  rw [Nat.one_mul, Nat.add_zero]
  have ht : d / 148 < (W.who v).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact hs
  obtain ⟨h1, h2⟩ := W.legOf_tag v ht
  rw [h2]
  unfold Who.turn
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hla]
  exact ⟨_, hsd, rfl, h1⟩

theorem drain_leg {p l : Nat} (hp : p < 4) (hl : l < 32) :
    ∃ a : Spot, a.d = d ∧ W.tag (W.at_ κ (d % 148) (12 + p) l) (W.legOf (W.at_ κ (d % 148) (12 + p) l) (1 * (d / 148) + 0)) = some (.drain (p == 0) (W.elAt κ d (12 + p) l) (d / 148 % 4) (Nat.ble 16 l) (W.lastAt κ d), a) ∧
      W.legOf (W.at_ κ (d % 148) (12 + p) l) (1 * (d / 148) + 0) + (W.who (W.at_ κ (d % 148) (12 + p) l)).skip = 7 + d / 148 := by
  obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 12 + p) (l := l) (by omega) (by omega) hl
  have hs := split_lt hd g1 g2
  have hla := last_same hd g1 g2
  have hsd := split_d (W := W) (d := d) g2 0
  unfold elAt
  generalize W.at_ κ (d % 148) (12 + p) l = v at *
  rw [Nat.one_mul, Nat.add_zero]
  have ht : d / 148 < (W.who v).turns := by unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact hs
  obtain ⟨h1, h2⟩ := W.legOf_tag v ht
  rw [h2]
  unfold Who.turn
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hla, g3, g4]
  rw [show decide (12 + p = 12) = (p == 0) by by_cases h : p = 0 <;> simp [h], show decide (15 < l) = Nat.ble 16 l from rfl]
  exact ⟨_, hsd, rfl, h1⟩
end

/-- The lanes of a warp are `Runs` over their legs of a split. -/
theorem runs_at {κ : Fin S.launches.length} (h : ∀ u : Threads S, u.1 = κ → X.Left u) {d w n i : Nat} (hw : w < 24) (h2 : 2 ≤ w) {P : Nat → Log}
    (hP : ∀ l < 32, ∃ x, W.tag (W.at_ κ (d % 148) w l) (W.legOf (W.at_ κ (d % 148) w l) (n * (d / 148) + i)) = some x ∧ x.1 ≠ .exit ∧ x.1.log = P l) : Runs P (W.numAt κ d w n i) := by
  have e := fun l => W.legOf_same (u := W.at_ κ (d % 148) w 0) (v := W.at_ κ (d % 148) w l) ((W.at_launch κ _ _ _).trans (W.at_launch κ _ _ _).symm) (n * (d / 148) + i)
  have R := W.runs h (c := d % 148) (by omega) hw h2 (j := W.legOf (W.at_ κ (d % 148) w 0) (n * (d / 148) + i)) (P := P) fun l hl => by rw [← e l]; exact hP l hl
  have : W.numAt κ d w n i = fun l => W.val (W.at_ κ (d % 148) w l) (W.legOf (W.at_ κ (d % 148) w 0) (n * (d / 148) + i)) := funext fun l => by unfold numAt; rw [e l]
  rw [this]; exact R

variable {W κ} {d : Nat}

/-- **A warp of Post over a split.** -/
theorem post_run (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64)) {g p : Nat} (hg : g < 2) (hp : p < 4) :
    PostRun g (d / 148 % 4) (d % 20) (W.lastAt κ d) (fun _ => W.elAt κ d (4 * g + 4 + p)) (fun i => Job.row ⟨S, κ⟩ (64 * (d / 20) + (16 * p + i))) (W.postAt κ d g p) := by
  have eg : (4 * g + 4 + p) / 4 - 1 = g := by omega
  have L := fun {l i} (hl : l < 32) (hi : i < 6) => split_leg (W := W) hd (w := 4 * g + 4 + p) (by omega) hl hi
  rw [eg] at L
  have A := fun {l} (hl : l < 32) => W.at_is κ (c := d % 148) (w := 4 * g + 4 + p) (l := l) (by omega) (by omega) hl
  have ne : ∀ i l, postTag g (d / 148 % 4) (W.lastAt κ d) (fun _ => W.elAt κ d (4 * g + 4 + p)) i l ≠ .exit := fun i l => by unfold postTag; split <;> [nofun; (split <;> nofun)]
  have full : ∀ {l i : Nat}, l < 32 → i < 6 → ∃ a : Spot, a.d = d ∧ W.tag (W.at_ κ (d % 148) (4 * g + 4 + p) l) (W.legOf (W.at_ κ (d % 148) (4 * g + 4 + p) l) (6 * (d / 148) + i)) = some (postTag g (d / 148 % 4) (W.lastAt κ d) (fun _ => W.elAt κ d (4 * g + 4 + p)) i l, a) ∧
      W.base (W.at_ κ (d % 148) (4 * g + 4 + p) l) (W.legOf (W.at_ κ (d % 148) (4 * g + 4 + p) l) (6 * (d / 148) + i)) + (postTag g (d / 148 % 4) (W.lastAt κ d) (fun _ => W.elAt κ d (4 * g + 4 + p)) i l).log.len ≤ (X.all (W.at_ κ (d % 148) (4 * g + 4 + p) l)).length ∧
      X.Here (W.at_ κ (d % 148) (4 * g + 4 + p) l) (W.base (W.at_ κ (d % 148) (4 * g + 4 + p) l) (W.legOf (W.at_ κ (d % 148) (4 * g + 4 + p) l) (6 * (d / 148) + i)) + (postTag g (d / 148 % 4) (W.lastAt κ d) (fun _ => W.elAt κ d (4 * g + 4 + p)) i l).log.len) := by
    intro l i hl hi
    obtain ⟨a, ha, h1, h2⟩ := L hl hi
    obtain ⟨n, h3, h4, h5⟩ := whole_leg (h _ (A hl).1) h1 (ne i l)
    exact ⟨a, ha, h1, h3.trans h4.le, h5.mono h3⟩
  have num : ∀ i l, W.postAt κ d g p i l = W.val (W.at_ κ (d % 148) (4 * g + 4 + p) l) (W.legOf (W.at_ κ (d % 148) (4 * g + 4 + p) l) (6 * (d / 148) + i)) := fun _ _ => rfl
  -- the lane's row
  have loads : ∀ i < 16, ∀ h < 256, h / 8 % 2 = g → postIn (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) 0 i h = (Job.row ⟨S, κ⟩ (64 * (d / 20) + (16 * p + i))).x (256 * (d % 20) + h) ∧
      ∀ r < 4, postIn (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) (r + 1) i h = (Job.row ⟨S, κ⟩ (64 * (d / 20) + (16 * p + i))).residual r (256 * (d % 20) + h) := fun i hi h hh hg' => by
    have hl : laneAt i h < 32 := by unfold laneAt; omega
    have hk : legAt h = h / 64 + 1 := rfl
    obtain ⟨a, ha, h1, h2, h3⟩ := full hl (show legAt h < 6 by omega)
    obtain ⟨g1, g2, g3, g4⟩ := A hl
    have M := post_loads W.begun h1 (g := g) (q := d / 148 % 4 % 2) (k := h / 64) (el := W.elAt κ d (4 * g + 4 + p) (laneAt i h)) (by unfold postTag; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl) h2 h3 hi hh hg' rfl g4
    rw [show Job.row ⟨S, (W.at_ κ (d % 148) (4 * g + 4 + p) (laneAt i h)).1⟩ = Job.row ⟨S, κ⟩ by rw [g1]] at M
    rw [g3, show (4 * g + 4 + p) % 4 = p by omega, ha, Nat.add_assoc (64 * _)] at M
    exact M
  have coefs : ∀ l < 32, ∀ b < 2, ∀ r < 4, postCoef (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) 0 b l r = (Job.row ⟨S, κ⟩ (64 * (d / 20) + (16 * p + (l / 4 + 8 * b)))).pre r ∧
      postCoef (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) 1 b l r = (Job.row ⟨S, κ⟩ (64 * (d / 20) + (16 * p + (l / 4 + 8 * b)))).post r ∧
      ∀ j < 4, postCoef (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) (j + 2) b l r = (Job.row ⟨S, κ⟩ (64 * (d / 20) + (16 * p + (l / 4 + 8 * b)))).comb j r := fun l hl b hb r hr => by
    obtain ⟨a, ha, h1, h2, h3⟩ := full hl (show 0 < 6 by omega)
    obtain ⟨g1, g2, g3, g4⟩ := A hl
    have M := coefs_loaded W.begun h1 (g := g) (q := d / 148 % 4) (el := W.elAt κ d (4 * g + 4 + p) l) rfl h2 h3 hb hr
    dsimp only at M
    rw [show Job.row ⟨S, (W.at_ κ (d % 148) (4 * g + 4 + p) l).1⟩ = Job.row ⟨S, κ⟩ by rw [g1]] at M
    rw [g3, g4, show (4 * g + 4 + p) % 4 = p by omega, ha, Nat.add_assoc (16 * p)] at M
    exact M
  exact {
    group := hg
    phase := by omega
    runs := fun j hj => W.runs_at h (by omega) (by omega) fun l hl => by
      obtain ⟨a, -, h1, -⟩ := L hl (show j < 6 by omega)
      exact ⟨_, h1, ne j l, rfl⟩
    next := fun j hj l hl n hn r hr t ht => by
      obtain ⟨a, -, h1, h2⟩ := L hl (show j < 6 by omega)
      obtain ⟨a', -, h1', h2'⟩ := L hl (show j + 1 < 6 by omega)
      have e : W.legOf (W.at_ κ (d % 148) (4 * g + 4 + p) l) (6 * (d / 148) + (j + 1)) = W.legOf (W.at_ κ (d % 148) (4 * g + 4 + p) l) (6 * (d / 148) + j) + 1 := by omega
      rw [num, num, e]
      rw [e] at h1'
      exact W.handed (h _ (A hl).1) h1 (ne j l) h1' (by omega) hr ht
    x := fun i hi h hh hg' => (loads i hi h hh hg').1
    residual := fun i hi h hh hg' => (loads i hi h hh hg').2
    pre := fun l hl b hb r hr => (coefs l hl b hb r hr).1
    post := fun l hl b hb r hr => (coefs l hl b hb r hr).2.1
    comb := fun l hl b hb j hj r hr => (coefs l hl b hb r hr).2.2 j hj }

/-- A sum that Post stores, by its stores. -/
theorem sum_store {g q : Nat} {el last : Bool} {t : Tag} (ht : t = .postE g el q false last) (hok : t.ok = true) {n b : Nat} (hn : n < 2) (hb : b < 2) :
    t.log.storesAt (2 * n + b) (225280 + 512 * n + 256 * g + 32 * b) .sum = true ∧ ∃ as, t.log.source (t.log.put (2 * n + b) 1) = some (one .add, as) := by
  have H := List.all_eq_true.1 sums_ok _ (Tag.mem_all _ hok)
  subst ht; dsimp only at H
  have H := List.all_eq_true.1 (List.all_eq_true.1 H n (List.mem_range.2 hn)) b (List.mem_range.2 hb)
  rw [Bool.and_eq_true] at H
  refine ⟨H.1, ?_⟩
  obtain ⟨⟨op, as⟩, h1, h2⟩ := Option.any_eq_some H.2
  exact ⟨as, by rw [← of_decide_eq_true h2]; exact h1⟩

/-- **What a lane loads of a worker's sum is what Post stored.** -/
theorem part_loaded (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64)) {u : Threads S} {j : Nat} {x : Tag × Spot} (h1 : u.1 = κ) (hbu : (W.who u).b = d % 148) (hx : W.tag u j = some x) (hne : x.1 ≠ .exit) (hj : j + (W.who u).skip = 7 + d / 148)
    {pc o : Nat} {r : Rel} (hit : x.1.log.loadsOn pc o r = true) {n g p i : Nat} (hn : n < 2) (hg : g < 2) (hp : p < 4) (hi : i < 16) (hA : o + r.at (W.who u).w (W.who u).l = 225280 + 512 * n + 256 * g + 4 * (16 * p + i)) :
    W.val u j (x.1.log.at pc 0 0) = postSum (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) n i := by
  have hl : 4 * (i % 8) < 32 := by omega
  obtain ⟨a, -, hy, hs⟩ := split_leg (W := W) hd (w := 4 * g + 4 + p) (by omega) hl (show 5 < 6 by omega)
  obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 4 * g + 4 + p) (l := 4 * (i % 8)) (by omega) (by omega) hl
  rw [show (4 * g + 4 + p) / 4 - 1 = g by omega] at hy
  have ht : postTag g (d / 148 % 4) (W.lastAt κ d) (fun _ => W.elAt κ d (4 * g + 4 + p)) 5 (4 * (i % 8)) = .postE g (W.elAt κ d (4 * g + 4 + p) (4 * (i % 8))) (d / 148 % 4) false (W.lastAt κ d) := by
    unfold postTag; rw [ite_eq_right (by omega), ite_eq_left rfl, show (4 * (i % 8) % 4 != 0) = false by simp]
  obtain ⟨hput, as, hsrc⟩ := sum_store ht (W.tag_ok _ hy) hn (show i / 8 < 2 by omega)
  have R := (post_run (W := W) h hd hg hp).runs 5 (by omega)
  obtain ⟨m, h3, h4, h5⟩ := whole_leg (h _ h1) hx hne
  exact sum_loaded W.begun hx (h3.trans h4.le) (h5.mono h3) hit hn hg (R := 16 * p + i) (by omega) hA hj (g1.trans h1.symm) (g2.trans hbu.symm) (by rw [g3]; omega) (by rw [g4]; omega) hy hs
    (m := 2 * n + i / 8) (by rw [show (16 * p + i) / 8 % 2 = i / 8 by omega]; exact hput) (AluOp.gives_f32_lt (R.source hl hsrc))

/-- **Warp 3 over a split.** -/
theorem coef_run (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64)) :
    CoefRun (d / 148 % 4) (W.lastAt κ d) (W.elAt κ d 3) (fun g i => postSum (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + i / 16)) (W.postAt κ d g (i / 16)) 1 (i % 16)) (W.coefAt κ d) where
  phase := by omega
  runs := W.runs_at h (by omega) (by omega) fun l hl => by
    obtain ⟨a, -, h1, -⟩ := coef_leg (W := W) hd hl
    exact ⟨_, h1, nofun, rfl⟩
  loads := fun g hg i hi => by
    obtain ⟨a, -, h1, h2⟩ := coef_leg (W := W) hd (show i % 32 < 32 by omega)
    obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 3) (l := i % 32) (by omega) (by omega) (by omega)
    have H := List.all_eq_true.1 sums_ok _ (Tag.mem_all _ (W.tag_ok _ h1))
    have H := List.all_eq_true.1 (List.all_eq_true.1 H g (List.mem_range.2 hg)) (i / 32) (List.mem_range.2 (by omega))
    exact part_loaded h hd g1 g2 h1 nofun h2 H (by omega) hg (by omega) (by omega) (by rw [g4]; simp only [Rel.at]; omega)

/-- **Warp `12 + p` over a split.** -/
theorem drain_run (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64)) {p : Nat} (hp : p < 4) :
    DrainRun p (d / 148 % 4) (d / 20) (Job.rows ⟨S, κ⟩) (W.lastAt κ d) (W.elAt κ d (12 + p)) (fun g i => postSum (postLeg g (d / 148 % 4) (W.lastAt κ d) fun _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d g p) 0 i) (fun i => W.productAt κ d (16 * p + i)) (W.drainAt κ d p) where
  warp := hp
  phase := by omega
  small := by
    have := (W.fits (W.at_ κ 0 0 0)).rows
    rw [W.rows_eq, W.at_launch] at this
    omega
  runs := W.runs_at h (by omega) (by omega) fun l hl => by
    obtain ⟨a, -, h1, -⟩ := drain_leg (W := W) hd hp hl
    exact ⟨_, h1, nofun, rfl⟩
  held := fun l hl => by
    obtain ⟨a, ha, h1, -⟩ := drain_leg (W := W) hd hp hl
    obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 12 + p) (l := l) (by omega) (by omega) hl
    refine ⟨(W.val_low _ h1 rfl).trans g3, (W.val_low _ h1 rfl).trans (by change a.d / 20 = _; rw [ha]), (W.val_low _ h1 rfl).trans ?_⟩
    change (W.who _).rows = _
    rw [W.rows_eq, g1]
  loads := fun g hg i hi => by
    obtain ⟨a, -, h1, h2⟩ := drain_leg (W := W) hd hp (show i < 32 by omega)
    obtain ⟨g1, g2, g3, g4⟩ := W.at_is κ (c := d % 148) (w := 12 + p) (l := i) (by omega) (by omega) (by omega)
    have H := List.all_eq_true.1 sums_ok _ (Tag.mem_all _ (W.tag_ok _ h1))
    rw [show Nat.ble 16 i = false from Bool.eq_false_iff.2 fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega)] at H
    have H := List.all_eq_true.1 H g (List.mem_range.2 hg)
    refine part_loaded h hd g1 g2 h1 nofun h2 (o := 225280 + 512 * 0 + 256 * g) (r := .drain) ?_ (by omega) hg hp hi (by rw [g3, g4]; simp only [Rel.at]; omega)
    rw [show Nat.ble 16 i = false from Bool.eq_false_iff.2 fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega)]
    exact H
  tensor := fun i hi j _ => by
    unfold productAt
    rw [show (16 * p + i) / 16 = p by omega, show (16 * p + i) % 16 = i by omega]

/-- **The warps over split `d`, a launch's lanes having left, reckon what the arithmetic says of the host's rows.** -/
theorem split_run (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64)) {b : Nat → RowOutput} {x1 : Nat → Nat → Nat}
    (hb : ∀ i < 64, ∀ h < 256, (∀ r < 4, (b i).residual r (256 * (d % 20) + h) = W.halfAt κ d r i h) ∧ x1 i (256 * (d % 20) + h) = W.halfAt κ d 4 i h) :
    SplitRun (d / 148 % 4) (d % 20) (d / 20) (Job.rows ⟨S, κ⟩) (W.lastAt κ d) (fun i => Job.row ⟨S, κ⟩ (64 * (d / 20) + i)) b x1 (W.squareAt κ d) (W.x1SquareAt κ d) (fun i j => W.productAt κ d i j)
      (fun g p _ => W.elAt κ d (4 * g + 4 + p)) (W.postAt κ d) (W.elAt κ d 3) (W.coefAt κ d) (fun p => W.elAt κ d (12 + p)) (W.drainAt κ d) where
  post := fun g hg p hp => post_run h hd hg hp
  coef := coef_run h hd
  drain := fun p hp => drain_run h hd hp
  stored := fun g hg p hp i hi h' hh hg' => by
    have e : ∀ r, W.halfAt κ d r (16 * p + i) h' = postOut (warpLeg (d / 148 % 4) (W.lastAt κ d) (fun g p _ => W.elAt κ d (4 * g + 4 + p)) g p) (W.postAt κ d g p) r i h' := fun r => by
      unfold halfAt; rw [hg', show (16 * p + i) / 16 = p by omega, show (16 * p + i) % 16 = i by omega]
    obtain ⟨h1, h2⟩ := hb (16 * p + i) (by omega) h' hh
    exact ⟨fun r hr => (h1 r hr).trans (e r), h2.trans (e 4)⟩
  squares := fun p hp i hi => by
    unfold squareAt; rw [show (16 * p + i) / 16 = p by omega, show (16 * p + i) % 16 = i by omega]
  x1Squares := fun i _ => rfl
end Ways
end Lachesis.MegaMhc
