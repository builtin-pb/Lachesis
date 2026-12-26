import Kernels.FA4Causal.Told0a
import Kernels.FA4Causal.Told0b
import Kernels.FA4Causal.Told0c
import Kernels.FA4Causal.Told0d
import Kernels.FA4Causal.Walk0

/-! # Warps 0 to 7 with their numbers

The stretches of `Told0a` to `Told0d` joined; a script wrote the states between them.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {F : List Entry}

section
variable (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8)
include h hW hw

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- A tile's first block, with its notes. -/
theorem firstV {po : Post} {i L g n m : Nat} (hL : L < q.nblocks)
    (cont : ∀ m (x p D : Nat → Nat) (M S e : Nat), Opens (sc k) (fun m => masked q (q.row0 L + rw_ (wp t) (ln t)) 0 m (x m)) M e → (∀ m < 128, Weighs (sc k) e (masked q (q.row0 L + rw_ (wp t) (ln t)) 0 m (x m)) (p m) (halfOf D m)) →
      Summed none p S → M < 2 ^ 32 → S < 2 ^ 32 → Go (fun ns => po (blockNotes (i + 1) 0 x 0 D ++ ns)) k d q t n 2568 m ([(2392, ind (q.reach L - 1 - q.whole_ L < 1)), (1049, (g + 1) % 2), (2390, wd (q.whole_ L)), (2249, ind (3 < wp t)), (1223, (q.row0 L + rw_ (wp t) (ln t))), (1082, wd (q.reach L - 1)), (1076, wd (q.reach L)), (1045, (g + 1 + i) % 2), (1046, i % 2), (1686, M), (2384, S)] ++ heldV k q t) F) :
    Go po k d q t (n + 1136) 1432 m ([(1030, q.tileX L), (1045, (g + 1 + i) % 2), (1046, i % 2), (1049, g % 2)] ++ heldV k q t) (⟨i + 1, 0, 0, .wait (heeded (wp t / 4)) (odd (g + i))⟩ :: (soft W (wp t) (ln t) i 0 g (g + i + 1) (pick [1468, 1470, 1472, 1474, 1948, 2377, 2386, 2395, 2396, 2408, 2409, 2410, 2412, 2413]) ++ F)) := by
  rw [soft_zero]
  refine first_a (n := n + 619) h hW hw hL fun f3 f5 f7 f9 f10 m hY hG hC hT => ?_
  refine first_b (n := n + 154) h hW hw (x := pick4 f3 f5 f7 f9 firstX) hY fun f51 m hS hWt => ?_
  refine first_c (n := n + 145) h hW hw fun m => ?_
  refine first_d (n := n) h hW hw (fun m hm => Weighs.lt (hWt m hm)) fun f92 m hSum hS1 => ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m (pick4 f3 f5 f7 f9 firstX) (fun m => f51 (firstP.getD m 0)) (cellOf fun i => f51 (firstQ.getD i 0)) (f10 1686) (f92 2384) (f51 1691) ⟨hG, _, hC, hS⟩ hWt hSum hT hS1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- A block that the mask cuts, with its notes. -/
theorem cutV {po : Post} {i L g j M S n m : Nat} (hL : L < q.nblocks) (hc : (j : Int) + 2 ≤ q.reach L) (hM : M < 2 ^ 32)
    (cont : ∀ m (x p D : Nat → Nat) (M' S' a e : Nat), Moves (sc k) (fun m => masked q (q.row0 L + rw_ (wp t) (ln t)) (j + 1) m (x m)) M M' a e → (∀ m < 128, Weighs (sc k) e (masked q (q.row0 L + rw_ (wp t) (ln t)) (j + 1) m (x m)) (p m) (halfOf D m)) →
      (∃ v, G .mul [S, a] v ∧ Summed (some v) p S') → M' < 2 ^ 32 → S' < 2 ^ 32 → Go (fun ns => po (blockNotes (i + 1) (j + 1) x a D ++ ns)) k d q t n 3697 m ([(2396, M'), (3721, ind (((j + 1 : Nat) : Int) ≠ q.reach L - 1 - q.whole_ L)), (1049, (g + 1) % 2), (2395, j + 1), (1045, (g + 1 + i) % 2), (1046, i % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach L - 1)), (2390, wd (q.whole_ L)), (2393, wd ((q.keys : Int) + ((q.row0 L + rw_ (wp t) (ln t)) : Nat))), (2394, wd (q.reach L - 2)), (1686, M'), (2384, S')] ++ heldV k q t) F) :
    Go po k d q t (n + 1124) 2573 m ([(1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach L - 1)), (2390, wd (q.whole_ L)), (2395, j), (2384, S), (2396, M), (2393, wd ((q.keys : Int) + ((q.row0 L + rw_ (wp t) (ln t)) : Nat))), (2394, wd (q.reach L - 2))] ++ heldV k q t) (soft W (wp t) (ln t) i (j + 1) g (g + i + 1) (pick [2591, 2593, 2595, 2597, 3076, 3506, 3515, 3524, 3525, 3537, 3538, 3539, 3541, 3542]) ++ F) := by
  rw [soft_next]
  refine cut_a (n := n + 620) (j := j) (c := j) h hW hw hL hc hM fun f102 f104 f106 f108 f109 m hY hB hT => ?_
  refine cut_b (n := n + 154) (j := j) (c := j) h hW hw hL hc hM (x := pick4 f102 f104 f106 f108 cutX) hY fun f201 m hS hWt => ?_
  refine cut_c (n := n + 145) (M := M) (S := S) h hW hw fun m => ?_
  refine cut_d (n := n) (M := M) (S := S) (j := j) (c := j) h hW hw (by first | exact hc | (have := reach_fits (L := L) h; omega)) (fun m hm => Weighs.lt (hWt m hm)) fun f303 m hSum hS1 => ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m (pick4 f102 f104 f106 f108 cutX) (fun m => f201 (cutP.getD m 0)) (cellOf fun i => f201 (cutQ.getD i 0)) (f109 1686) (f303 2384) (f109 3016) (f201 3023) (hB.moves hS) hWt hSum hT hS1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- A block that no mask cuts, with its notes. -/
theorem allV {po : Post} {i L g j c M S n m : Nat} (hL : L < q.nblocks) (hc : c < 2 ^ 30) (hj : (j : Int) + 2 ≤ q.reach L) (hwh : q.reach L - 2 - j < q.whole_ L) (hM : M < 2 ^ 32)
    (cont : ∀ m (x p D : Nat → Nat) (M' S' a e : Nat), Moves (sc k) (fun m => masked q (q.row0 L + rw_ (wp t) (ln t)) (j + 1) m (x m)) M M' a e → (∀ m < 128, Weighs (sc k) e (masked q (q.row0 L + rw_ (wp t) (ln t)) (j + 1) m (x m)) (p m) (halfOf D m)) →
      (∃ v, G .mul [S, a] v ∧ Summed (some v) p S') → M' < 2 ^ 32 → S' < 2 ^ 32 → Go (fun ns => po (blockNotes (i + 1) (j + 1) x a D ++ ns)) k d q t n 4367 m ([(3725, M'), (4590, ind (((c + 1 : Nat) : Int) ≠ min (q.reach L - 1) (q.whole_ L))), (3724, c + 1), (1045, (g + 1 + i) % 2), (1049, (g + 1) % 2), (1046, i % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach L - 1) (q.whole_ L))), (1686, M'), (2384, S')] ++ heldV k q t) F) :
    Go po k d q t (n + 664) 3703 m ([(1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach L - 1) (q.whole_ L))), (3724, c), (2384, S), (3725, M)] ++ heldV k q t) (soft W (wp t) (ln t) i (j + 1) g (g + i + 1) (pick [3720, 3738, 3756, 3774, 3811, 4177, 4186, 4195, 4196, 4208, 4209, 4210, 4212, 4213]) ++ F) := by
  rw [soft_next]
  refine all_a (n := n + 555) (j := j) h hW hw hL hc hj hwh hM fun f402 f403 f404 f405 f406 f407 f408 f409 m hY hB hT => ?_
  refine all_b (n := n + 153) (j := j) h hW hw hL hc hj hwh hM (x := pick4 f402 f404 f406 f408 allX) hY fun f501 m hS hWt => ?_
  refine all_c (n := n + 144) (M := M) (S := S) h hW hw fun m => ?_
  refine all_d (n := n) (M := M) (S := S) (j := j) h hW hw (by first | exact hc | (have := reach_fits (L := L) h; omega)) (fun m hm => Weighs.lt (hWt m hm)) fun f603 m hSum hS1 => ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m (pick4 f402 f404 f406 f408 allX) (fun m => f501 (allP.getD m 0)) (cellOf fun i => f501 (allQ.getD i 0)) (f409 1686) (f603 2384) (f409 3950) (f501 3957) (hB.moves hS) hWt hSum hT hS1)
/-- The blocks of keys that no mask cuts, `r + 1` of them still to come. -/
theorem all_told {i G N : Nat} {R : Post} (hL : W.block k t.1 i < q.nblocks)
    (cont : ∀ {po : Post} m M S, (∀ ns, R ns → po (endNotes (i + 1) (W.n k q t.1 i) S M ++ ns)) → Go po k d q t N 4368 m ([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t)), (2384, S), (1686, M)] ++ heldV k q t) F) : ∀ (r : Nat) {po : Post} (j c m m0 M S : Nat),
    ((c + r + 1 : Nat) : Int) = min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)) → j = q.cutBy (W.block k t.1 i) + c → W.K k q t.1 i + (j + 1) + (r + 1) = G → j + 1 + (r + 1) = W.n k q t.1 i → M < 2 ^ 32 →
    (∀ ns ns', Later (i + 1) (sc k) (W.n k q t.1 i) (fun j m x => masked q (q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) j m x) (j + 1) M S ns → R ns' → po (ns ++ ns')) →
    Go po k d q t (N + 1150 * (r + 1)) 3703 m ([(1045, ((W.K k q t.1 i + (j + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, c), (2384, S), (3725, M)] ++ heldV k q t) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  have h1 := whole_fits (L := W.block k t.1 i) h
  have h2 := reach_fits (L := W.block k t.1 i) h
  have h4 := cutBy_eq (q := q) (L := W.block k t.1 i)
  intro r
  induction r with
  | zero =>
    intro po j c m m0 M S hr hj hG hn hM hp
    rw [run_next, part_all (by omega)]
    refine Flow.Go.mono (n := N + 1 + 664) ?_ (by omega)
    refine allV h hW hw hL (by omega) (by omega) (by omega) hM fun m x p D M' S' a e a1 a2 a3 a4 a5 => ?_
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    subst hG
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (j + 1) + 1) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1) + 1) % 2), (2249, ind (3 < wp t)), (2384, S'), (1686, M')] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m M' S' fun ns hns => by
      have := hp _ _ (.block (by omega) a1 a2 a3 (by rw [show j + 1 + 1 = W.n k q t.1 i by omega]; exact .done)) hns
      rw [List.append_assoc] at this; exact this)
  | succ r ih =>
    intro po j c m m0 M S hr hj hG hn hM hp
    rw [run_next, part_all (by omega)]
    refine Flow.Go.mono (n := N + 1150 * (r + 1) + 1 + 664) ?_ (by omega)
    refine allV h hW hw hL (by omega) (by omega) (by omega) hM fun m x p D M' S' a e a1 a2 a3 a4 a5 => ?_
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by omega)]; decide) ?_
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, (c + 1)), (2384, S'), (3725, M')] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (ih (j + 1) (c + 1) m _ M' S' (by omega) (by omega) (by omega) (by omega) a4 fun ns ns' hl hR => by
      have := hp _ _ (.block (by omega) a1 a2 a3 hl) hR
      rw [List.append_assoc] at this; exact this)

/-- Behind the blocks that the mask cuts, `r` blocks still to come. -/
theorem midV {i G N : Nat} {R po : Post} (hL : W.block k t.1 i < q.nblocks) (cont : ∀ {po : Post} m M S, (∀ ns, R ns → po (endNotes (i + 1) (W.n k q t.1 i) S M ++ ns)) → Go po k d q t N 4368 m ([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t)), (2384, S), (1686, M)] ++ heldV k q t) F)
    {r m m0 M S : Nat} (hr : q.cutBy (W.block k t.1 i) + 1 + r = W.n k q t.1 i) (hG : W.K k q t.1 i + W.n k q t.1 i = G) (hM : M < 2 ^ 32)
    (hp : ∀ ns ns', Later (i + 1) (sc k) (W.n k q t.1 i) (fun j m x => masked q (q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) j m x) (q.cutBy (W.block k t.1 i) + 1) M S ns → R ns' → po (ns ++ ns')) :
    Go po k d q t (N + 1150 * r + 5) 3698 m ([(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (1686, M), (2384, S)] ++ heldV k q t) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) r (q.cutBy (W.block k t.1 i) + 1) m0 ++ F) := by
  have T := h.text t
  have h1 := whole_fits (L := W.block k t.1 i) h
  have h2 := reach_fits (L := W.block k t.1 i) h
  have h3 : (W.n k q t.1 i : Int) - 1 = _ := cut_whole (q := q) (L := W.block k t.1 i)
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (min_wd rfl rfl (by constructor <;> omega) (by constructor <;> omega) rfl) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (lt_wd rfl (show 1 = wd 1 from rfl) (by constructor <;> omega) (by decide) rfl) ?_
  by_cases hm : min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)) < 1
  · refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hm]; decide) ?_
    obtain rfl : r = 0 := by omega
    obtain rfl : W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1) = G := by omega
    refine Flow.Go.mono (n := N) ?_ (by omega)
    have hn : W.n k q t.1 i = q.cutBy (W.block k t.1 i) + 1 := hr.symm
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t)), (2384, S), (1686, M)] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont m M S fun ns hns => hp _ _ (by rw [hn]; exact .done) hns)
  · refine Flow.Go.past T rfl rfl rfl (ind_zero hm) ?_
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := M) rfl ?_
    refine Flow.Go.mono (n := N + 1150 * (r + 1)) ?_ (by omega)
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, 0), (2384, S), (3725, M)] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (all_told h hW hw hL cont r (q.cutBy (W.block k t.1 i)) 0 m m0 M S (by omega) rfl (by omega) (by omega) hM hp)

/-- The blocks of keys that the mask cuts, and the others behind them. -/
theorem cut_told {i G N : Nat} {R : Post} (hL : W.block k t.1 i < q.nblocks) (cont : ∀ {po : Post} m M S, (∀ ns, R ns → po (endNotes (i + 1) (W.n k q t.1 i) S M ++ ns)) → Go po k d q t N 4368 m ([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t)), (2384, S), (1686, M)] ++ heldV k q t) F)
    (hG : W.K k q t.1 i + W.n k q t.1 i = G) : ∀ (r : Nat) {po : Post} (j m m0 M S : Nat), j + 1 ≤ q.cutBy (W.block k t.1 i) → j + 1 + (r + 1) = W.n k q t.1 i → M < 2 ^ 32 →
    (∀ ns ns', Later (i + 1) (sc k) (W.n k q t.1 i) (fun j m x => masked q (q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) j m x) (j + 1) M S ns → R ns' → po (ns ++ ns')) →
    Go po k d q t (N + 1150 * (r + 1) + 10) 2573 m ([(1045, ((W.K k q t.1 i + (j + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, j), (2384, S), (2396, M), (2393, wd ((q.keys : Int) + ((q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) : Nat))), (2394, wd (q.reach (W.block k t.1 i) - 2))] ++ heldV k q t) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  have h3 : (W.n k q t.1 i : Int) - 1 = _ := cut_whole (q := q) (L := W.block k t.1 i)
  have h1 := whole_fits (L := W.block k t.1 i) h
  have h2 := reach_fits (L := W.block k t.1 i) h
  have h4 := cutBy_eq (q := q) (L := W.block k t.1 i)
  intro r
  induction r with
  | zero =>
    intro po j m m0 M S hj hn hM hp
    have hl : j + 1 = q.cutBy (W.block k t.1 i) := by omega
    rw [run_next, part_cut hj]
    refine Flow.Go.mono (n := N + 6 + 1124) ?_ (by omega)
    refine cutV h hW hw hL (by omega) hM fun m x p D M' S' a e a1 a2 a3 a4 a5 => ?_
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    have next := fun m0 (po : Post) => midV (r := 0) (m := m) (m0 := m0) (M := M') (S := S') (po := po) h hW hw hL cont (by omega) hG a4
    rw [← hl] at next
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (1686, M'), (2384, S')] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (next _ _ fun ns ns' hl hR => by
      have := hp _ _ (.block (by omega) a1 a2 a3 hl) hR
      rw [List.append_assoc] at this; exact this)
  | succ r ih =>
    intro po j m m0 M S hj hn hM hp
    rw [run_next, part_cut hj]
    refine Flow.Go.mono (n := N + 1150 * (r + 1) + 11 + 1124) ?_ (by omega)
    refine cutV h hW hw hL (by omega) hM fun m x p D M' S' a e a1 a2 a3 a4 a5 => ?_
    have step : ∀ {ns ns'}, Later (i + 1) (sc k) (W.n k q t.1 i) (fun j m x => masked q (q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) j m x) (j + 1 + 1) M' S' ns → R ns' → po (blockNotes (i + 1) (j + 1) x a D ++ (ns ++ ns')) := fun hl hR => by
      have := hp _ _ (.block (by omega) a1 a2 a3 hl) hR
      rw [List.append_assoc] at this; exact this
    rcases Nat.eq_or_lt_of_le hj with hl | hl
    · refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
      have next := fun m0 (po : Post) => midV (r := r + 1) (m := m) (m0 := m0) (M := M') (S := S') (po := po) h hW hw hL cont (by omega) hG a4
      rw [← hl] at next
      refine Flow.Go.mono (n := N + 1150 * (r + 1) + 5) ?_ (by omega)
      exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (1686, M'), (2384, S')] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (next _ _ fun ns ns' hl hR => step hl hR)
    · refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by omega)]; decide) ?_
      exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, (j + 1)), (2384, S'), (2396, M'), (2393, wd ((q.keys : Int) + ((q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) : Nat))), (2394, wd (q.reach (W.block k t.1 i) - 2))] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (ih (j + 1) m _ M' S' hl (by omega) a4 fun ns ns' hl hR => step hl hR)

set_option maxRecDepth 20000 in
/-- One tile. -/
theorem tile_told {i N m m0 : Nat} {R po : Post} (hi : i < W.T) (cont : ∀ m, Go R k d q t N 4419 m ([(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, ((W.K k q t.1 (i + 1)) + i) % 2), (1049, (W.K k q t.1 (i + 1)) % 2)] ++ heldV k q t) F)
    (hp : ∀ ns ns', Told0 (i + 1) (sc k) (W.n k q t.1 i) (fun j m x => masked q (q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) j m x) ns → R ns' → po (ns ++ ns')) :
    Go po k d q t (N + 1150 * W.n k q t.1 i + 1210) 1432 m ([(1030, q.tileX (W.block k t.1 i)), (1045, ((W.K k q t.1 i) + 1 + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i) % 2)] ++ heldV k q t) (step0 k q t.1 W (wp t) (ln t) i m0 ++ F) := by
  have T := h.text t
  have hL := hW.block (h.cta t) hi
  have h1 := whole_fits (L := W.block k t.1 i) h
  have h2 := reach_fits (L := W.block k t.1 i) h
  have h3 : (W.n k q t.1 i : Int) - 1 = _ := cut_whole (q := q) (L := W.block k t.1 i)
  have h4 := cutBy_eq (q := q) (L := W.block k t.1 i)
  have e : step0 k q t.1 W (wp t) (ln t) i m0 ++ F = run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (W.n k q t.1 i) 0 m0 ++ (⟨i + 1, W.n k q t.1 i, 0, .st fun l => scaleAt (wp t / 4) (rowOf (wp t) l)⟩ :: ⟨i + 1, W.n k q t.1 i, 1, .st fun l => maxAt (wp t / 4) (rowOf (wp t) l)⟩ :: ⟨i + 1, W.n k q t.1 i, 2, .bar 4376 (bar_ (wp t)) 64 false⟩ ::
      ⟨i + 1, W.n k q t.1 i, 3, .wait answered (odd (i + 1))⟩ :: ⟨i + 1, W.n k q t.1 i, 4, .told (W.resp i)⟩ :: ⟨i + 1, W.n k q t.1 i, 5, .fence (.proxy (.sp .shared))⟩ :: ⟨i + 1, W.n k q t.1 i, 6, .arrive noted 0⟩ :: F) := by
    unfold step0 answer; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e]
  have fin_ : ∀ {po : Post} m M S, (∀ ns, R ns → po (endNotes (i + 1) (W.n k q t.1 i) S M ++ ns)) → Go po k d q t (N + 51) 4368 m ([(1045, ((W.K k q t.1 (i + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 (i + 1)) % 2), (2249, ind (3 < wp t)), (2384, S), (1686, M)] ++ heldV k q t) _ :=
    fun {po} m M S hR => end_a (N := W.n k q t.1 i) (n := N) (m := m) (S := S) (M := M) h hW hw hi fun m => Go.post hR (cont m)
  obtain ⟨r, hr⟩ : ∃ r, W.n k q t.1 i = r + 1 := ⟨W.n k q t.1 i - 1, by omega⟩
  rw [show ∀ g, run g (W.n k q t.1 i) 0 m0 = run g (r + 1) 0 m0 from fun g => by rw [hr], run_next, part_first]
  refine Flow.Go.mono (n := N + 1150 * r + 70 + 1136) ?_ (by omega)
  refine firstV h hW hw hL fun m x p D M S e a1 a2 a3 a4 a5 => ?_
  by_cases hc : q.reach (W.block k t.1 i) - 1 - q.whole_ (W.block k t.1 i) < 1
  · refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hc]; decide) ?_
    have next := fun m0 (po : Post) => midV (r := r) (m := m) (m0 := m0) (M := M) (S := S) (po := po) h hW hw hL fin_ (by omega) rfl a4
    rw [show q.cutBy (W.block k t.1 i) = 0 by omega] at next
    refine Flow.Go.mono (n := N + 51 + 1150 * r + 5) ?_ (by omega)
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (0 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (0 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (1686, M), (2384, S)] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (next _ _ fun ns ns' hl hR => by
      have := hp _ _ (.mk (by omega) a1 a2 a3 hl) hR
      rw [List.append_assoc] at this; exact this)
  · refine Flow.Go.past T rfl rfl rfl (ind_zero hc) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := wd ((q.keys : Int) + ((q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) : Nat))) (add_wd (keys_wd h).1 (wd_nat (n := (q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t))) (by have := h.host.words.1; have := row0_lt (L := W.block k t.1 i) h; have := rw_lt hw (l := ln t) (Nat.mod_lt _ (by decide)); omega)).symm rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := wd (q.reach (W.block k t.1 i) - 2)) (dec2_wd rfl rfl) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := M) rfl ?_
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Flow.Go.mono (n := N + 51 + 1150 * (r + 1) + 10) ?_ (by omega)
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 i + (0 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (0 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, 0), (2384, S), (2396, M), (2393, wd ((q.keys : Int) + ((q.row0 (W.block k t.1 i) + rw_ (wp t) (ln t)) : Nat))), (2394, wd (q.reach (W.block k t.1 i) - 2))] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cut_told h hW hw hL fin_ rfl r 0 m _ M S (by omega) (by omega) a4 fun ns ns' hl hR => by
      have := hp _ _ (.mk (by omega) a1 a2 a3 hl) hR
      rw [List.append_assoc] at this; exact this)

/-- The way out. -/
theorem leaveV {po : Post} {n m : Nat} {b : Regs} (hb : b.lookup 36 = some (wp t)) (h0 : po []) : Go po k d q t (n + 5) 4427 m b [] := by
  have T := h.text t
  refine Go.keep (b' := [(36, wp t)]) ⟨hb, trivial⟩ ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 4 * (wp t / 4)) ((by decide +kernel : ∀ w < 8, AluOp.apply (.and 32) [w, 4294967292] = 4 * (w / 4)) _ hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) ((by decide +kernel : ∀ w < 8, AluOp.apply (.setp .ne 32 false) [4 * (w / 4), 8] = 1) _ hw) ?_
  exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.exit h rfl rfl h0)

theorem tiles_told : ∀ (r : Nat) {po : Post} (i m m0 : Nat), i + (r + 1) = W.T → (∀ ns, Tiles0 k q t.1 W (wp t) (ln t) i ns → po ns) →
    Go po k d q t ((1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1)) 1432 m ([(1030, q.tileX (W.block k t.1 i)), (1045, ((W.K k q t.1 i) + 1 + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i) % 2)] ++ heldV k q t) (run (step0 k q t.1 W (wp t) (ln t)) (r + 1) i m0 ++ fin0 k q t.1 W (wp t)) := by
  have T := h.text t
  intro r
  induction r with
  | zero =>
    intro po i m m0 hi hp
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run_next]
    refine Flow.Go.mono (n := 20 + 1150 * W.n k q t.1 i + 1210) ?_ (by omega)
    refine tile_told (N := 20) (R := Tiles0 k q t.1 W (wp t) (ln t) (i + 1)) h hW hw (by omega) (fun m => ?_) fun ns ns' h1 h2 => hp _ (.tile (by omega) h1 h2)
    refine Flow.Go.past T rfl rfl rfl (by rw [flagOf_eq hW (by omega)]; exact ind_zero (by omega)) ?_
    unfold fin0; rw [← hi]
    refine Flow.Go.mono (n := 5 + 7) ?_ (by omega)
    exact Go.keep (b' := ([(1045, ((W.K k q t.1 (i + 1)) + (i + 1) + 1) % 2)] ++ heldV k q t)) (Keeps.app (a := [(1045, ((W.K k q t.1 (i + 1)) + (i + 1) + 1) % 2)]) ⟨congrArg some (by omega), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (fin_a (n := 5) (z := i + 1) (g := W.K k q t.1 (i + 1)) h hW hw fun m => leaveV h hW hw rfl (hi ▸ .done))
  | succ r ih =>
    intro po i m m0 hi hp
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run_next, Nat.mul_succ]
    refine Flow.Go.mono (n := (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 1 + 1150 * W.n k q t.1 i + 1210) ?_ (by omega)
    refine tile_told (N := (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 1) (R := Tiles0 k q t.1 W (wp t) (ln t) (i + 1)) h hW hw (by omega) (fun m => ?_) fun ns ns' h1 h2 => hp _ (.tile (by omega) h1 h2)
    refine Flow.Go.taken T rfl rfl rfl (by rw [flagOf_eq hW (by omega), ind_one (by omega)]; decide) ?_
    exact Go.keep (b' := ([(1030, q.tileX (W.block k t.1 (i + 1))), (1045, ((W.K k q t.1 (i + 1)) + 1 + (i + 1)) % 2), (1046, (i + 1) % 2), (1049, (W.K k q t.1 (i + 1)) % 2)] ++ heldV k q t)) (Keeps.app (a := [(1030, q.tileX (W.block k t.1 (i + 1))), (1045, ((W.K k q t.1 (i + 1)) + 1 + (i + 1)) % 2), (1046, (i + 1) % 2), (1049, (W.K k q t.1 (i + 1)) % 2)]) ⟨rfl, congrArg some (by omega), rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (ih (i + 1) m _ (by omega) fun ns h => h)

set_option maxRecDepth 20000 in
/-- **Warps 0 to 7, with their notes.** -/
theorem told0 {m : Nat} : Go (Tiles0 k q t.1 W (wp t) (ln t) 0) k d q t (enough q) 1378 m (base k q t)
      (start0 ++ (run (step0 k q t.1 W (wp t) (ln t)) W.T 0 (m + mets start0) ++ fin0 k q t.1 W (wp t))) := by
  have T := h.text t
  have hT := hW.few
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  have hE : (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 2 + 52 + 2 ≤ enough q := by
    unfold enough
    have h5 : (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1) + (6000 * ((q.keys + 127) / 128 + 3)) := by omega
      _ = (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1 + 1) := (Nat.mul_succ _ _).symm
      _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (q.nblocks + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine Flow.Go.mono ?_ hE
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) ((by decide +kernel : ∀ w < 8, AluOp.apply (.setp .gt 32 true) [w, 7] = 0) _ hw) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.keep (b' := base k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine begin0 (n := (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 2) h hW hw fun m => ?_
  rw [hr]
  refine Flow.Go.mono (n := (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1)) ?_ (by omega)
  exact Go.keep (b' := ([(1030, q.tileX (W.block k t.1 0)), (1045, ((W.K k q t.1 0) + 1 + 0) % 2), (1046, 0 % 2), (1049, (W.K k q t.1 0) % 2)] ++ heldV k q t)) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (tiles_told h hW hw r 0 m _ (by omega) fun ns h => h)
#print axioms told0
end
end Lachesis.FA4Causal.V
