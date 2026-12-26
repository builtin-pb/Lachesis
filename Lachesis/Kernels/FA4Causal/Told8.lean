import Kernels.FA4Causal.Told8a
import Kernels.FA4Causal.Told8b
import Kernels.FA4Causal.Told8c
import Kernels.FA4Causal.Told8d
import Kernels.FA4Causal.Walk8

/-! # Warps 8 to 11 with their numbers

The stretches of `Told8a` to `Told8d` joined; a script wrote the states between them.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {F : List Entry}

section
variable (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12)
include h hW hw

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The sums of half 0, scaled where the vote says so, with the notes. -/
theorem half0V {po : Post} {i L j m0 n m : Nat} {z : Int} (cont : ∀ m ns, Scaled (i + 1) (j + 1) 0 ns → Go (fun ns' => po (ns ++ ns')) k d q t n 4801 m ([(5174, 1), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t) F) :
    Go po k d q t (n + 236) 4571 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t) (scale_ W (wp t) i (j + 1) 0 m0 4571 4576 4796 4797 [(4587, 4613), (4614, 4639), (4640, 4665), (4666, 4691), (4692, 4717), (4718, 4743), (4744, 4769), (4770, 4795)] ++ F) := by
  have T := h.text t
  rw [scale_cons]
  refine Flow.Go.mono (n := n + 225 + 5) ?_ (by omega)
  refine sc0a h hW hw fun f2 v4776 m hb0 => ?_
  refine Go.vote h rfl rfl rfl fun v hv hh => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (a_eq _ _) ?_
  cases hb : W.hot (wp t) (m0 + 1) with
  | false =>
    rw [hb] at hh
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by rw [show v = 0 by simpa using hh])]; decide) ?_
    refine Flow.Go.mono (n := n + 3) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (sc0z h hW hw fun m => cont m _ (.no (below_ hb0)))
  | true =>
    have hv0 : v ≠ 0 := hh.2 hb
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Flow.Go.mono (n := n + 3 + 219) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z), (4776, v4776)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (sc0h h hW hw fun f102 f103 f104 f105 f106 f107 f108 f109 f110 f111 f112 f113 f114 f115 f116 f117 m hT => Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (sc0z h hW hw fun m => cont m _ (.yes (below_ hb0) hT)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The sums of half 1, scaled where the vote says so, with the notes. -/
theorem half1V {po : Post} {i L j m0 n m : Nat} {z : Int} (cont : ∀ m ns, Scaled (i + 1) (j + 1) 1 ns → Go (fun ns' => po (ns ++ ns')) k d q t n 5031 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t) F) :
    Go po k d q t (n + 236) 4801 m ([(5174, 1), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t) (scale_ W (wp t) i (j + 1) 1 m0 4801 4805 5026 5027 [(4817, 4843), (4844, 4869), (4870, 4895), (4896, 4921), (4922, 4947), (4948, 4973), (4974, 4999), (5000, 5025)] ++ F) := by
  have T := h.text t
  rw [scale_cons]
  refine Flow.Go.mono (n := n + 226 + 4) ?_ (by omega)
  refine sc1a h hW hw fun f11 v5176 m hb0 => ?_
  refine Go.vote h rfl rfl rfl fun v hv hh => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (a_eq _ _) ?_
  cases hb : W.hot (wp t) (m0 + 1) with
  | false =>
    rw [hb] at hh
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by rw [show v = 0 by simpa using hh])]; decide) ?_
    refine Flow.Go.mono (n := n + 3) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (sc1z h hW hw fun m => cont m _ (.no (below_ hb0)))
  | true =>
    have hv0 : v ≠ 0 := hh.2 hb
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Flow.Go.mono (n := n + 3 + 220) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z), (5176, v5176)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (sc1h h hW hw fun f202 f203 f204 f205 f206 f207 f208 f209 f210 f211 f212 f213 f214 f215 f216 f217 m hT => Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (4775, wd z)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (sc1z h hW hw fun m => cont m _ (.yes (below_ hb0) hT)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The later blocks of keys, `r + 1` of them still to come. -/
theorem keysV {i N : Nat} {R : Post} {r0 r1 : Prop} [Decidable r0] [Decidable r1] (hL : W.block k t.1 i < q.nblocks)
    (cont : ∀ {po : Post} m, (∀ ns ns', Later8 (i + 1) (sc k) (W.n k q t.1 i) r0 r1 (W.n k q t.1 i) ns → R ns' → po (ns ++ ns')) → Go po k d q t N 5034 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ heldV8 k q t) F) :
    ∀ (r : Nat) {po : Post} (j m m0 : Nat), j + 1 + (r + 1) = W.n k q t.1 i → (∀ ns ns', Later8 (i + 1) (sc k) (W.n k q t.1 i) r0 r1 (j + 1) ns → R ns' → po (ns ++ ns')) →
    Go po k d q t (N + 480 * (r + 1)) 4571 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd ((j : Int) - q.reach (W.block k t.1 i)))] ++ heldV8 k q t) (run (part8 W (wp t) i) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  have h2 := reach_fits (L := W.block k t.1 i) h
  intro r
  induction r with
  | zero =>
    intro po j m m0 hn hp
    have hv : (W.n k q t.1 i : Int) = _ := visits_more (q := q) (L := W.block k t.1 i) (fun hh => by have : W.n k q t.1 i = 1 := visits_one hh; omega)
    rw [run8_next, part8_next]
    refine Flow.Go.mono (n := N + 4 + 236 + 236) ?_ (by omega)
    refine half0V h hW hw fun m ns0 a0 => half1V h hW hw fun m ns1 a1 => ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (add_wd rfl (show 1 = wd 1 from rfl) rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (ne_wd rfl (show 4294967295 = wd (-1) from rfl) (by constructor <;> omega) (by decide) rfl) ?_
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    refine Flow.Go.mono (n := N) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m fun ns ns' hl hR => by
      have := hp _ _ (.block (by omega) a0 a1 (by rw [show j + 1 + 1 = W.n k q t.1 i by omega]; exact hl)) hR
      simp only [List.append_assoc] at this; exact this)
  | succ r ih =>
    intro po j m m0 hn hp
    have hv : (W.n k q t.1 i : Int) = _ := visits_more (q := q) (L := W.block k t.1 i) (fun hh => by have : W.n k q t.1 i = 1 := visits_one hh; omega)
    rw [run8_next, part8_next]
    refine Flow.Go.mono (n := N + 480 * (r + 1) + 3 + 236 + 236) ?_ (by omega)
    refine half0V h hW hw fun m ns0 a0 => half1V h hW hw fun m ns1 a1 => ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (add_wd rfl (show 1 = wd 1 from rfl) rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (ne_wd rfl (show 4294967295 = wd (-1) from rfl) (by constructor <;> omega) (by decide) rfl) ?_
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by omega)]; decide) ?_
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((j + 1 : Nat) : Int) - q.reach (W.block k t.1 i)))] ++ heldV8 k q t)) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((j + 1 : Nat) : Int) - q.reach (W.block k t.1 i)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (congrArg wd (by omega)), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (ih (j + 1) m _ (by omega) fun ns ns' hl hR => by
      have := hp _ _ (.block (by omega) a0 a1 hl) hR
      simp only [List.append_assoc] at this; exact this)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The log-sum-exp of the lane's two rows. -/
theorem lse8V {po R : Post} {i L N n m S0 M0 S1 M1 : Nat} (hL : L < q.nblocks) (cont : ∀ m, Go R k d q t n 5782 m ([(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t) F)
    (hp : ∀ l0 l1 ns', LogW (sc k) (S0 % 2 ^ 32) (M0 % 2 ^ 32) l0 → LogW (sc k) (S1 % 2 ^ 32) (M1 % 2 ^ 32) l1 → R ns' →
      po ((if q.row0 L + rowOf (wp t) (ln t) < q.queries then [⟨i + 1, N, 100, [l0]⟩] else []) ++ ((if q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries then [⟨i + 1, N, 101, [l1]⟩] else []) ++ ns'))) :
    Go po k d q t (n + 40) 5748 m ([(6517, rowOf (wp t) (ln t)), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (5578, S0), (5579, M0), (5582, (if nonzero (S0 % 2 ^ 32) then 1 else 0)), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t) (only (q.row0 L + rowOf (wp t) (ln t) < q.queries) [⟨i + 1, N, 100, .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t))⟩] ++
      (only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, N, 101, .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t) + 128)⟩] ++ F)) := by
  have T := h.text t
  have hH := tileH_lt (L := L) h
  have hB := tileB_lt h hL
  have second : ∀ {po : Post} m, (∀ l1 ns', LogW (sc k) (S1 % 2 ^ 32) (M1 % 2 ^ 32) l1 → R ns' → po ((if q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries then [⟨i + 1, N, 101, [l1]⟩] else []) ++ ns')) →
      Go po k d q t (n + 14) 5771 m ([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t) (only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, N, 101, .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t) + 128)⟩] ++ F) := fun {po} m hp => by
    refine Flow.Go.mono (n := n + 3 + 9) ?_ (by omega)
    refine lse8b h hW hw fun f721 m a1 => ?_
    by_cases hr : q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries
    · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) xs = xs from fun xs => ite_eq_left hr]
      refine Flow.Go.past T rfl rfl rfl (ind_zero (not_not.2 hr)) ?_
      refine Go.stl h (v := lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t) + 128)) rfl rfl (congrArg some (lse_on.trans (Nat.mod_eq_of_lt (lse_fits h ⟨hr, hH, hB⟩)))) rfl rfl ⟨hr, hH, hB⟩ ?_
      refine Flow.Go.mono (n := n) ?_ (by omega)
      exact Go.keep (b' := ([(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (Go.post (fun ns hR => by have := hp _ ns a1 hR; rw [ite_eq_left hr] at this; exact this) (cont m))
    · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) xs = [] from fun xs => ite_eq_right hr]
      refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hr]; decide) ?_
      refine Flow.Go.mono (n := n) ?_ (by omega)
      exact Go.keep (b' := ([(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (Go.post (fun ns hR => by have := hp _ ns a1 hR; rw [ite_eq_right hr] at this; exact this) (cont m))
  refine Flow.Go.mono (n := n + 17 + 21) ?_ (by omega)
  refine lse8a h hW hw hL fun f701 m a0 => ?_
  by_cases hr : q.row0 L + rowOf (wp t) (ln t) < q.queries
  · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) < q.queries) xs = xs from fun xs => ite_eq_left hr]
    refine Flow.Go.past T rfl rfl rfl (ind_zero (not_not.2 hr)) ?_
    refine Go.stl h (v := lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t))) rfl rfl (congrArg some (lse_here (lse_fits h ⟨hr, hH, hB⟩))) rfl rfl ⟨hr, hH, hB⟩ ?_
    refine Flow.Go.mono (n := n + 14) ?_ (by omega)
    exact Go.keep (b' := ([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (second m fun l1 ns' a1 hR => by have := hp _ l1 ns' a0 a1 hR; rw [ite_eq_left hr] at this; exact this)
  · rw [show ∀ xs, only (q.row0 L + rowOf (wp t) (ln t) < q.queries) xs = [] from fun xs => ite_eq_right hr]
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hr]; decide) ?_
    refine Flow.Go.mono (n := n + 14) ?_ (by omega)
    exact Go.keep (b' := ([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (second m fun l1 ns' a1 hR => by have := hp _ l1 ns' a0 a1 hR; rw [ite_eq_right hr] at this; exact this)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- One tile. -/
theorem tile_sumsV {po R : Post} {i N m m0 : Nat} (hi : i < W.T) (cont : ∀ m, Go R k d q t N 5835 m ([(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)] ++ heldV8 k q t) F)
    (hp : ∀ ns ns', Later8 (i + 1) (sc k) (W.n k q t.1 i) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) < q.queries) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128 < q.queries) 1 ns → R ns' → po (ns ++ ns')) :
    Go po k d q t (N + 480 * W.n k q t.1 i + 1400) 4547 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4678, q.tileX (W.block k t.1 i))] ++ heldV8 k q t) (step8 k q t.1 W (wp t) (ln t) i m0 ++ F) := by
  have T := h.text t
  have hL := hW.block (h.cta t) hi
  have h2 := reach_fits (L := W.block k t.1 i) h
  have e : step8 k q t.1 W (wp t) (ln t) i m0 ++ F = run (part8 W (wp t) i) (W.n k q t.1 i) 0 m0 ++ (layOut (wp t) i (W.n k q t.1 i) 0 5035 5386 [5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] ++ (layOut (wp t) i (W.n k q t.1 i) 1 5391 5743 [5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] ++
      (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) < q.queries) [⟨i + 1, W.n k q t.1 i, 100, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t))⟩] ++
        (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, W.n k q t.1 i, 101, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128)⟩] ++ (answer W i (W.n k q t.1 i) 102 ++ F))))) := by
    unfold step8; simp only [List.append_assoc]
  rw [e]
  have fin_ : ∀ {po : Post} m, (∀ ns ns', Later8 (i + 1) (sc k) (W.n k q t.1 i) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) < q.queries) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128 < q.queries) (W.n k q t.1 i) ns → R ns' → po (ns ++ ns')) →
      Go po k d q t (N + 900) 5034 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ heldV8 k q t) (layOut (wp t) i (W.n k q t.1 i) 0 5035 5386 [5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] ++ (layOut (wp t) i (W.n k q t.1 i) 1 5391 5743 [5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] ++
      (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) < q.queries) [⟨i + 1, W.n k q t.1 i, 100, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t))⟩] ++
        (only (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128 < q.queries) [⟨i + 1, W.n k q t.1 i, 101, .stl (q.tileH (W.block k t.1 i)) (q.tileB (W.block k t.1 i)) (q.row0 (W.block k t.1 i) + rowOf (wp t) (ln t) + 128)⟩] ++ (answer W i (W.n k q t.1 i) 102 ++ F))))) := fun {po} m hp => by
    refine Flow.Go.mono (n := N + 53 + 40 + 157 + 160 + 156 + 161) ?_ (by omega)
    refine lay0a (N := W.n k q t.1 i) h hW hw fun f203 f205 f206 f207 f208 f210 f211 f212 f213 v5578 v5579 m hrc0 hu0 hq00 hq01 hq02 hq03 => ?_
    refine lay0b (N := W.n k q t.1 i) h hW hw hrc0.1 fun f302 f303 f304 f305 f307 f308 f309 f310 m hq04 hq05 hq06 hq07 => ?_
    refine lay1a (N := W.n k q t.1 i) h hW hw fun f401 f403 f404 f405 f406 f408 f409 f410 f411 v6049 v6050 m hrc1 hu1 hq10 hq11 hq12 hq13 => ?_
    refine lay1b (N := W.n k q t.1 i) h hW hw hrc1.1 fun f502 f503 f504 f505 f507 f508 f509 f510 m hq14 hq15 hq16 hq17 => ?_
    refine Go.keep (b' := ([(6517, rowOf (wp t) (ln t)), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (5578, v5578), (5579, v5579), (5582, (if nonzero (v5578 % 2 ^ 32) then 1 else 0)), (6049, v6049), (6050, v6050), (6052, (if nonzero (v6049 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t)) (Keeps.app (a := [(6517, rowOf (wp t) (ln t)), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (5578, v5578), (5579, v5579), (5582, (if nonzero (v5578 % 2 ^ 32) then 1 else 0)), (6049, v6049), (6050, v6050), (6052, (if nonzero (v6049 % 2 ^ 32) then 1 else 0))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (hu0), rfl, rfl, congrArg some (hu1), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (lse8V (R := R) h hW hw hL (fun m => end8 (N := W.n k q t.1 i) h hW hw hi cont) fun l0 l1 ns' hl0 hl1 hR' => ?_)
    have := hp _ _ (.done (o0 := (fun c => oct [f205, f207, f210, f212, f302, f304, f307, f309] layO0 c % 2 ^ 32)) (D0 := (octW [f206, f208, f211, f213, f303, f305, f308, f310] layC0)) (o1 := (fun c => oct [f403, f405, f408, f410, f502, f504, f507, f509] layO1 c % 2 ^ 32)) (D1 := (octW [f404, f406, f409, f411, f503, f505, f508, f510] layC1)) ⟨_, hrc0, all8 fun i hi e he => by dsimp only; rw [oct_at he, half_at, octW_at he]; interval_cases i; exacts [hq00 e he, hq01 e he, hq02 e he, hq03 e he, hq04 e he, hq05 e he, hq06 e he, hq07 e he]⟩ ⟨_, hrc1, all8 fun i hi e he => by dsimp only; rw [oct_at he, half_at, octW_at he]; interval_cases i; exacts [hq10 e he, hq11 e he, hq12 e he, hq13 e he, hq14 e he, hq15 e he, hq16 e he, hq17 e he]⟩ hl0 hl1) hR'
    simp only [List.append_assoc] at this
    exact this
  obtain ⟨r, hr⟩ : ∃ r, W.n k q t.1 i = r + 1 := ⟨W.n k q t.1 i - 1, by have := World.n_pos (k := k) (q := q) (c := t.1) (W := W) i; omega⟩
  rw [show ∀ g, run g (W.n k q t.1 i) 0 m0 = run g (r + 1) 0 m0 from fun g => by rw [hr], run8_next, part8_zero hw]
  refine Flow.Go.mono (n := N + 480 * r + 1360 + 21) ?_ (by omega)
  refine head8 h hW hw hL fun m => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (lt_wd rfl (show 2 = wd 2 from rfl) (by constructor <;> omega) (by decide) rfl) ?_
  by_cases hc : q.reach (W.block k t.1 i) < 2
  · obtain rfl : r = 0 := by have : W.n k q t.1 i = 1 := visits_one hc; omega
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hc]; decide) ?_
    refine Flow.Go.mono (n := N + 900) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)])] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (fin_ m fun ns ns' hl hR => hp ns ns' ((show W.n k q t.1 i = 1 from hr) ▸ hl) hR)
  · have hv : (W.n k q t.1 i : Int) = _ := visits_more hc
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Flow.Go.past T rfl rfl rfl (ind_zero hc) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (neg_wd rfl rfl) ?_
    refine Flow.Go.mono (n := N + 900 + 480 * (r + 1)) ?_ (by omega)
    exact Go.keep (b' := ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((0 : Nat) : Int) - q.reach (W.block k t.1 i)))] ++ heldV8 k q t)) (Keeps.app (a := [(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4755, AluOp.apply (.not 32) [q.tileX (W.block k t.1 i)]), (4775, wd (((0 : Nat) : Int) - q.reach (W.block k t.1 i)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (congrArg wd (by omega)), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (keysV h hW hw hL fin_ r 0 m _ (by omega) hp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem tiles_told8 : ∀ (r : Nat) {po : Post} (i m m0 : Nat), i + (r + 1) = W.T → (∀ ns, Tiles8 k q t.1 W (wp t) (ln t) i ns → po ns) →
    Go po k d q t ((480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1)) 4547 m ([(4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB (W.block k t.1 i)), (4690, q.tileH (W.block k t.1 i)), (4678, q.tileX (W.block k t.1 i))] ++ heldV8 k q t) (run (step8 k q t.1 W (wp t) (ln t)) (r + 1) i m0 ++ fin8 W) := by
  have T := h.text t
  intro r
  induction r with
  | zero =>
    intro po i m m0 hi hp
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run8_next]
    refine Flow.Go.mono (n := 10 + 480 * W.n k q t.1 i + 1400) ?_ (by omega)
    refine tile_sumsV (N := 10) (R := Tiles8 k q t.1 W (wp t) (ln t) (i + 1)) h hW hw (by omega) (fun m => ?_) fun ns ns' h1 h2 => hp _ (.tile (by omega) h1 h2)
    refine Flow.Go.past T rfl rfl rfl (by rw [flagOf_eq hW (by omega)]; exact ind_zero (by omega)) ?_
    unfold fin8; rw [← hi]
    refine Flow.Go.mono (n := 2 + 2) ?_ (by omega)
    exact Go.keep (b' := ([(4649, ((i + 1) + 1) % 2)] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (fin8a (n := 2) (z := i + 1) h hW hw fun m => Go.exit h rfl rfl (hi ▸ .done))
  | succ r ih =>
    intro po i m m0 hi hp
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run8_next, Nat.mul_succ]
    refine Flow.Go.mono (n := (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) + 1 + 480 * W.n k q t.1 i + 1400) ?_ (by omega)
    refine tile_sumsV (N := (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) + 1) (R := Tiles8 k q t.1 W (wp t) (ln t) (i + 1)) h hW hw (by omega) (fun m => ?_) fun ns ns' h1 h2 => hp _ (.tile (by omega) h1 h2)
    refine Flow.Go.taken T rfl rfl rfl (by rw [flagOf_eq hW (by omega), ind_one (by omega)]; decide) ?_
    exact Go.keep (b' := ([(4649, ((i + 1) + 1) % 2), (4752, (i + 1) % 2), (4754, (i + 1) % 2), (4688, q.tileB (W.block k t.1 (i + 1))), (4690, q.tileH (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1)))] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (ih (i + 1) m _ (by omega) fun ns h => h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **Warps 8 to 11, with their notes.** -/
theorem told8 {m : Nat} : Go (Tiles8 k q t.1 W (wp t) (ln t) 0) k d q t (enough q) 1378 m (base k q t) (start8 ++ (run (step8 k q t.1 W (wp t) (ln t)) W.T 0 (m + mets start8) ++ fin8 W)) := by
  have T := h.text t
  have hT := hW.few
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  have hE : (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) + 117 + 5 ≤ enough q := by
    unfold enough
    have h5 : (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1) ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1) + (6000 * ((q.keys + 127) / 128 + 3)) := by omega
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
  refine begin8 (n := (480 * ((q.keys + 127) / 128 + 1) + 1420) * (r + 1)) h hW hw fun m => ?_
  rw [hr]
  exact Go.keep (b' := ([(4649, (0 + 1) % 2), (4752, 0 % 2), (4754, 0 % 2), (4688, q.tileB (W.block k t.1 0)), (4690, q.tileH (W.block k t.1 0)), (4678, q.tileX (W.block k t.1 0))] ++ heldV8 k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (tiles_told8 h hW hw r 0 m _ (by omega) fun ns h => h)
#print axioms told8
end
end Lachesis.FA4Causal.V
