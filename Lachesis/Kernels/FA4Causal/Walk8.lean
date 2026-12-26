import Kernels.FA4Causal.Walk8d

/-! # Warps 8 to 11 scale the sums, lay the output out and store the log-sum-exp

The stretches of `Walk8a` to `Walk8d` joined: the blocks of keys of a tile, its end, then the tiles. A script wrote the states between them.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {F : List Entry}

theorem scale_cons {w i j u m p0 p1 p2 p3 : Nat} {p : List (Nat × Nat)} : scale_ W w i j u m p0 p1 p2 p3 p ++ F =
    ⟨i + 1, j, 50 * u, .bar p0 (bar_ (w - 8 + 4 * u)) 64 true⟩ :: ⟨i + 1, j, 50 * u + 1, .ld fun l => scaleAt u (rowOf w l)⟩ :: ⟨i + 1, j, 50 * u + 2, .arrive (heeded u) 0⟩ :: ⟨i + 1, j, 50 * u + 3, .vote p1 (W.hot w (m + 1))⟩ ::
      ((if W.hot w (m + 1) then ⟨i + 1, j, 50 * u + 4, .fence .tcAfter⟩ :: again i j (50 * u + 5) (256 + 128 * u) p ++ [⟨i + 1, j, 50 * u + 25, .tcwait p2 true⟩, ⟨i + 1, j, 50 * u + 26, .tcwait p3 false⟩] else []) ++
        (⟨i + 1, j, 50 * u + 27, .fence .tcBefore⟩ :: ⟨i + 1, j, 50 * u + 28, .arrive (ready u) 0⟩ :: F)) := by
  unfold scale_; simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem run8_next {f : Nat → Nat → List Entry} {n j m : Nat} : run f (n + 1) j m ++ F = f j m ++ (run f n (j + 1) (m + mets (f j m)) ++ F) := List.append_assoc ..

theorem part8_next {i j m : Nat} : part8 W (wp t) i (j + 1) m ++ F = scale_ W (wp t) i (j + 1) 0 m 4571 4576 4796 4797 [(4587, 4613), (4614, 4639), (4640, 4665), (4666, 4691), (4692, 4717), (4718, 4743), (4744, 4769), (4770, 4795)] ++
    (scale_ W (wp t) i (j + 1) 1 (m + mets (scale_ W (wp t) i (j + 1) 0 m 4571 4576 4796 4797 [(4587, 4613), (4614, 4639), (4640, 4665), (4666, 4691), (4692, 4717), (4718, 4743), (4744, 4769), (4770, 4795)])) 4801 4805 5026 5027 [(4817, 4843), (4844, 4869), (4870, 4895), (4896, 4921), (4922, 4947), (4948, 4973), (4974, 4999), (5000, 5025)] ++ F) := List.append_assoc ..
theorem part8_zero {i m : Nat} (hw : 8 ≤ wp t ∧ wp t < 12) : part8 W (wp t) i 0 m = [⟨i + 1, 0, 0, .bar 4563 (bar_ (wp t - 8)) 64 true⟩, ⟨i + 1, 0, 1, .arrive (heeded 0) 0⟩, ⟨i + 1, 0, 2, .bar 4566 (bar_ (wp t - 8 + 4)) 64 true⟩, ⟨i + 1, 0, 3, .arrive (heeded 1) 0⟩] := by
  rw [show wp t - 8 + 4 = wp t - 4 by omega]; rfl

theorem lse_here {q : Call} {B H r : Nat} (h : lseW q B H r < 2 ^ 64) : ofInt 64 ((lseW q B H r % 2 ^ 64 : Nat) + (0 : Int)) = lseW q B H r := by
  rw [Nat.mod_eq_of_lt h, Int.add_zero]; exact ofInt_nat h

section
variable (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12)
include h hW hw

set_option maxRecDepth 20000 in
/-- The sums of half 0, scaled where the vote says so. -/
theorem half0 {i L j m0 n m : Nat} {z : Int} {f : Nat → Nat} (cont : ∀ f m, Go k d q t n 4801 m (([(5174, 1), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) ++ fr [4753] f) F) :
    Go k d q t (n + 236) 4571 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) ++ fr [4753] f) (scale_ W (wp t) i (j + 1) 0 m0 4571 4576 4796 4797 [(4587, 4613), (4614, 4639), (4640, 4665), (4666, 4691), (4692, 4717), (4718, 4743), (4744, 4769), (4770, 4795)] ++ F) := by
  have T := h.text t
  rw [scale_cons]
  refine (sc0a (n := n + 229) h hW hw fun f m => ?_).mono (by omega)
  refine Go.vote h rfl rfl rfl fun v hv hh => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (a_eq _ _) ?_
  cases hb : W.hot (wp t) (m0 + 1) with
  | false =>
    rw [hb] at hh
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by rw [show v = 0 by simpa using hh])]; decide) ?_
    refine Flow.Go.mono (n := n + 3) ?_ (by omega)
    exact Go.slim [4781, 4780, 4649, 4752, 4754, 4688, 4690, 4755, 4775, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 4776, 4779] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => sc0z h hW hw cont
  | true =>
    have hv0 : v ≠ 0 := hh.2 hb
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Flow.Go.mono (n := n + 3 + 219) ?_ (by omega)
    exact Go.slim [4781, 4780, 4649, 4752, 4754, 4688, 4690, 4755, 4775, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 4776, 4779] [4753, 4776] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => sc0h h hW hw fun f m => sc0z h hW hw cont

set_option maxRecDepth 20000 in
/-- The sums of half 1, scaled where the vote says so. -/
theorem half1 {i L j m0 n m : Nat} {z : Int} {f : Nat → Nat} (cont : ∀ f m, Go k d q t n 5031 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) ++ fr [4753] f) F) :
    Go k d q t (n + 236) 4801 m (([(5174, 1), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) ++ fr [4753] f) (scale_ W (wp t) i (j + 1) 1 m0 4801 4805 5026 5027 [(4817, 4843), (4844, 4869), (4870, 4895), (4896, 4921), (4922, 4947), (4948, 4973), (4974, 4999), (5000, 5025)] ++ F) := by
  have T := h.text t
  rw [scale_cons]
  refine (sc1a (n := n + 229) h hW hw fun f m => ?_).mono (by omega)
  refine Go.vote h rfl rfl rfl fun v hv hh => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (a_eq _ _) ?_
  cases hb : W.hot (wp t) (m0 + 1) with
  | false =>
    rw [hb] at hh
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by rw [show v = 0 by simpa using hh])]; decide) ?_
    refine Flow.Go.mono (n := n + 3) ?_ (by omega)
    exact Go.slim [5180, 5179, 4649, 4752, 4754, 4688, 4690, 4755, 4775, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 5176, 5178] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => sc1z h hW hw cont
  | true =>
    have hv0 : v ≠ 0 := hh.2 hb
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Flow.Go.mono (n := n + 3 + 220) ?_ (by omega)
    exact Go.slim [5180, 5179, 4649, 4752, 4754, 4688, 4690, 4755, 4775, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 5176, 5178] [4753, 5176] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => sc1h h hW hw fun f m => sc1z h hW hw cont


set_option maxRecDepth 20000 in
/-- The later blocks of keys, `r + 1` of them still to come. -/
theorem keys8 {i N : Nat} (cont : ∀ f m, Go k d q t N 5034 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ held8 k q t) ++ fr [4753] f) F) : ∀ (r j m m0 : Nat) (f : Nat → Nat), j + 1 + (r + 1) = W.n k q t.1 i →
    Go k d q t (N + 480 * (r + 1)) 4571 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd ((j : Int) - q.reach (W.block k t.1 i)))] ++ held8 k q t) ++ fr [4753] f) (run (part8 W (wp t) i) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  have h2 := reach_fits (L := W.block k t.1 i) h
  intro r
  induction r with
  | zero =>
    intro j m m0 f hn
    have hv : (W.n k q t.1 i : Int) = _ := visits_more (q := q) (L := W.block k t.1 i) (fun hh => by have : W.n k q t.1 i = 1 := visits_one hh; omega)
    rw [run8_next, part8_next]
    refine Flow.Go.mono (n := N + 4 + 236 + 236) ?_ (by omega)
    refine half0 h hW hw fun f m => half1 h hW hw fun f m => ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (add_wd rfl (show 1 = wd 1 from rfl) rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (ne_wd rfl (show 4294967295 = wd (-1) from rfl) (by constructor <;> omega) (by decide) rfl) ?_
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Flow.Go.mono (n := N) ?_ (by omega)
    exact Go.slim [5576, 4775, 4649, 4752, 4754, 4688, 4690, 4755, 4775, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => cont f m
  | succ r ih =>
    intro j m m0 f hn
    have hv : (W.n k q t.1 i : Int) = _ := visits_more (q := q) (L := W.block k t.1 i) (fun hh => by have : W.n k q t.1 i = 1 := visits_one hh; omega)
    rw [run8_next, part8_next]
    refine Flow.Go.mono (n := N + 480 * (r + 1) + 3 + 236 + 236) ?_ (by omega)
    refine half0 h hW hw fun f m => half1 h hW hw fun f m => ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (add_wd rfl (show 1 = wd 1 from rfl) rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (ne_wd rfl (show 4294967295 = wd (-1) from rfl) (by constructor <;> omega) (by decide) rfl) ?_
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by omega)]; decide) ?_
    exact Go.slim [5576, 4775, 4649, 4752, 4754, 4688, 4690, 4755, 4775, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((j + 1 : Nat) : Int) - q.reach (W.block k t.1 i)))] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((j + 1 : Nat) : Int) - q.reach (W.block k t.1 i)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (congrArg wd (by omega)), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => ih (j + 1) m _ f (by omega)

set_option maxRecDepth 20000 in
/-- The log-sum-exp of the lane's two rows. -/
theorem lse8 {i L N n m : Nat} {f : Nat → Nat} (hL : L < q.nblocks) (cont : ∀ f m, Go k d q t n 5782 m (([(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) ++ fr [4753] f) F) :
    Go k d q t (n + 40) 5748 m (([(6517, rowOf (wp t) (ln t)), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L])] ++ held8 k q t) ++ fr [4753, 5578, 5579, 5582, 6049, 6050, 6052] f) (only (q.row0 L + rowOf (wp t) (ln t) < q.queries) [⟨i + 1, N, 100, .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t))⟩] ++
      (only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, N, 101, .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t) + 128)⟩] ++ F)) := by
  have T := h.text t
  have hH := tileH_lt (L := L) h
  have hB := tileB_lt h hL
  have second : ∀ f m, Go k d q t (n + 14) 5771 m (([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) ++ fr [4753, 6049, 6050, 6052] f) (only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, N, 101, .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t) + 128)⟩] ++ F) := fun f m => by
    refine (lse8b (n := n + 3) h hW hw fun f m => ?_).mono (by omega)
    by_cases hr : q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries
    · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) xs = xs from fun xs => ite_eq_left hr]
      refine Flow.Go.past T rfl rfl rfl (ind_zero (not_not.2 hr)) ?_
      refine Go.stl h (v := lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t) + 128)) rfl rfl (congrArg some (lse_on.trans (Nat.mod_eq_of_lt (lse_fits h ⟨hr, hH, hB⟩)))) rfl rfl ⟨hr, hH, hB⟩ ?_
      refine Flow.Go.mono (n := n) ?_ (by omega)
      exact Go.slim [6548, 6539, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6545] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => cont f m
    · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) xs = [] from fun xs => ite_eq_right hr]
      refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hr]; decide) ?_
      refine Flow.Go.mono (n := n) ?_ (by omega)
      exact Go.slim [6548, 6539, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6545] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => cont f m
  refine (lse8a (n := n + 17) h hW hw hL fun f m => ?_).mono (by omega)
  by_cases hr : q.row0 L + rowOf (wp t) (ln t) < q.queries
  · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) < q.queries) xs = xs from fun xs => ite_eq_left hr]
    refine Flow.Go.past T rfl rfl rfl (ind_zero (not_not.2 hr)) ?_
    refine Go.stl h (v := lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t))) rfl rfl (congrArg some (lse_here (lse_fits h ⟨hr, hH, hB⟩))) rfl rfl ⟨hr, hH, hB⟩ ?_
    refine Flow.Go.mono (n := n + 14) ?_ (by omega)
    exact Go.slim [6539, 6535, 6528, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6049, 6050, 6052, 6533] [4753, 6049, 6050, 6052] rfl (by decide +kernel) (b' := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => second f m
  · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) < q.queries) xs = [] from fun xs => ite_eq_right hr]
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hr]; decide) ?_
    refine Flow.Go.mono (n := n + 14) ?_ (by omega)
    exact Go.slim [6539, 6535, 6528, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6049, 6050, 6052, 6533] [4753, 6049, 6050, 6052] rfl (by decide +kernel) (b' := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => second f m

set_option maxRecDepth 20000 in
/-- One tile. -/
theorem tile_sums {i N m m0 : Nat} {f : Nat → Nat} (hi : i < W.T) (cont : ∀ f m, Go k d q t N 5835 m (([(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)] ++ held8 k q t) ++ fr [4753] f) F) :
    Go k d q t (N + 480 * W.n k q t.1 i + 1400) 4547 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4678, q.tileX (W.block k t.1 i))] ++ held8 k q t) ++ fr [4753] f) (step8 k q t.1 W (wp t) (ln t) i m0 ++ F) := by
  have T := h.text t
  have hL := hW.block (h.cta t) hi
  have h2 := reach_fits (L := W.block k t.1 i) h
  have e : step8 k q t.1 W (wp t) (ln t) i m0 ++ F = run (part8 W (wp t) i) (W.n k q t.1 i) 0 m0 ++ (layOut (wp t) i (W.n k q t.1 i) 0 5035 5386 [5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] ++ (layOut (wp t) i (W.n k q t.1 i) 1 5391 5743 [5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] ++
      (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) < q.queries) [⟨i + 1, W.n k q t.1 i, 100, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t))⟩] ++
        (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, W.n k q t.1 i, 101, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128)⟩] ++ (answer W i (W.n k q t.1 i) 102 ++ F))))) := by
    unfold step8; simp only [List.append_assoc]
  rw [e]
  have fin_ : ∀ f m, Go k d q t (N + 900) 5034 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ held8 k q t) ++ fr [4753] f) (layOut (wp t) i (W.n k q t.1 i) 0 5035 5386 [5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] ++ (layOut (wp t) i (W.n k q t.1 i) 1 5391 5743 [5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] ++
      (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) < q.queries) [⟨i + 1, W.n k q t.1 i, 100, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t))⟩] ++
        (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, W.n k q t.1 i, 101, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128)⟩] ++ (answer W i (W.n k q t.1 i) 102 ++ F))))) := fun f m => by
    refine Flow.Go.mono (n := N + 53 + 40 + 157 + 160 + 156 + 161) ?_ (by omega)
    refine lay0a (N := W.n k q t.1 i) h hW hw fun f m => ?_
    refine lay0b (N := W.n k q t.1 i) h hW hw fun f m => ?_
    refine lay1a (N := W.n k q t.1 i) h hW hw fun f m => ?_
    refine lay1b (N := W.n k q t.1 i) h hW hw fun f m => ?_
    refine lse8 h hW hw hL fun f m => ?_
    exact end8 (N := W.n k q t.1 i) h hW hw hi cont
  obtain ⟨r, hr⟩ : ∃ r, W.n k q t.1 i = r + 1 := ⟨W.n k q t.1 i - 1, by have := World.n_pos (k := k) (q := q) (c := t.1) (W := W) i; omega⟩
  rw [show ∀ g, run g (W.n k q t.1 i) 0 m0 = run g (r + 1) 0 m0 from fun g => by rw [hr], run8_next, part8_zero hw]
  refine (head8 (n := N + 480 * r + 1360) h hW hw hL fun f m => ?_).mono (by omega)
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (lt_wd rfl (show 2 = wd 2 from rfl) (by constructor <;> omega) (by decide) rfl) ?_
  by_cases hc : q.reach (W.block k t.1 i) < 2
  · obtain rfl : r = 0 := by have : W.n k q t.1 i = 1 := visits_one hc; omega
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hc]; decide) ?_
    refine Flow.Go.mono (n := N + 900) ?_ (by omega)
    exact Go.slim [4774, 4770, 4755, 4649, 4752, 4754, 4688, 4690, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => fin_ f m
  · have hv : (W.n k q t.1 i : Int) = _ := visits_more hc
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Flow.Go.past T rfl rfl rfl (ind_zero hc) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (neg_wd rfl rfl) ?_
    refine Flow.Go.mono (n := N + 900 + 480 * (r + 1)) ?_ (by omega)
    exact Go.slim [4775, 4774, 4770, 4755, 4649, 4752, 4754, 4688, 4690, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((0 : Nat) : Int) - q.reach (W.block k t.1 i)))] ++ held8 k q t) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((0 : Nat) : Int) - q.reach (W.block k t.1 i)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (congrArg wd (by omega)), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => keys8 h hW hw fin_ r 0 m _ f (by omega)

set_option maxRecDepth 20000 in
theorem loop8 : ∀ (r i m m0 : Nat) (f : Nat → Nat), i + (r + 1) = W.T →
    Go k d q t ((480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1)) 4547 m (([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4678, q.tileX (W.block k t.1 i))] ++ held8 k q t) ++ fr [4753] f) (run (step8 k q t.1 W (wp t) (ln t)) (r + 1) i m0 ++ fin8 W) := by
  have T := h.text t
  intro r
  induction r with
  | zero =>
    intro i m m0 f hi
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run8_next]
    refine (tile_sums (N := 10) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.past T rfl rfl rfl (by rw [flagOf_eq hW (by omega)]; exact ind_zero (by omega)) ?_
    unfold fin8; rw [← hi]
    exact Go.slim [4752, 4690, 4688, 4678, 6553, 4649, 4754, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [] rfl (by decide +kernel) (b' := [(4649, ((i + 1) + 1) % 2)] ++ held8 k q t) (Keeps.app (a := [(4649, ((i + 1) + 1) % 2)]) ⟨rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => (fin8a (n := 2) (z := i + 1) h hW hw fun f m => Go.exit h rfl rfl).mono (by omega)
  | succ r ih =>
    intro i m m0 f hi
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run8_next, Nat.mul_succ]
    refine (tile_sums (N := (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) + 1) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.taken T rfl rfl rfl (by rw [flagOf_eq hW (by omega), ind_one (by omega)]; decide) ?_
    exact Go.slim [4752, 4690, 4688, 4678, 6553, 4649, 4754, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(4649, ((i + 1) + 1) % 2), (4752, (i + 1) % 2), (4754, (i + 1) % 2), (4688, q.tileB (W.block k t.1 (i + 1))), (4690, q.tileH (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1)))] ++ held8 k q t) (Keeps.app (a := [(4649, ((i + 1) + 1) % 2), (4752, (i + 1) % 2), (4754, (i + 1) % 2), (4688, q.tileB (W.block k t.1 (i + 1))), (4690, q.tileH (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => ih (i + 1) m _ f (by omega)
end

set_option maxRecDepth 20000 in
theorem walk8 {m : Nat} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) :
    Go k d q t (enough q) 1378 m (base k q t) (start8 ++ (run (step8 k q t.1 W (wp t) (ln t)) W.T 0 (m + mets start8) ++ fin8 W)) := by
  have T := h.text t
  have hT := hW.few
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  have hE : (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) + 200 ≤ enough q := by
    unfold enough
    calc _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1) + (6000 * ((q.keys + 127) / 128 + 3)) := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1 + 1) := (Nat.mul_succ _ _).symm
      _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (q.nblocks + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine Flow.Go.mono ?_ hE
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) ((by decide +kernel : ∀ w < 12, 8 ≤ w → AluOp.apply (.setp .gt 32 true) [w, 7] = 1) _ hw.2 hw.1) ?_
  refine Flow.Go.taken T rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 8) ((by decide +kernel : ∀ w < 12, 8 ≤ w → AluOp.apply (.and 32) [w, 4294967292] = 8) _ hw.2 hw.1) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.keep (b' := base k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine Flow.Go.mono (n := (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) + 117) ?_ (by omega)
  refine begin8 (f := id) h hW hw fun f m => ?_
  rw [hr]
  exact Go.slim [4754, 4752, 4751, 4750, 4749, 4748, 4747, 4746, 4745, 4744, 4743, 4742, 4741, 4740, 4739, 4738, 4737, 4735, 4734, 4733, 4729, 4728, 4718, 4709, 4706, 4703, 4702, 4701, 4700, 4690, 4688, 4683, 4682, 4678, 4659, 4658, 4651, 4649, 4645, 4644, 4643, 4642, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136, 4753] [4753] rfl (by decide +kernel) (b' := [(4649, (0 + 1) % 2), (4752, 0 % 2), (4754, 0 % 2), (4688, q.tileB (W.block k t.1 0)), (4690, q.tileH (W.block k t.1 0)), (4678, q.tileX (W.block k t.1 0))] ++ held8 k q t) (Keeps.app (a := [(4649, (0 + 1) % 2), (4752, 0 % 2), (4754, 0 % 2), (4688, q.tileB (W.block k t.1 0)), (4690, q.tileH (W.block k t.1 0)), (4678, q.tileX (W.block k t.1 0))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => loop8 h hW hw r 0 m _ f (by omega)
#print axioms walk8
end Lachesis.FA4Causal
