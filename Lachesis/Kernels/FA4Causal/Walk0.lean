import Kernels.FA4Causal.Walk0d

/-! # Warps 0 to 7 turn scores into probabilities

The stretches of `Walk0a` to `Walk0d` joined: the blocks of keys of a tile, then the tiles. A script wrote the states between them.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {F : List Entry} {p : Nat → Nat}

theorem soft_zero {i g v : Nat} : soft W (wp t) (ln t) i 0 g v p ++ F = (⟨i + 1, 0, 1, .wait (scored (wp t / 4)) (odd (g + 1))⟩ ::
    ⟨i + 1, 0, 2, .fence .tcAfter⟩ ::
    ⟨i + 1, 0, 3, .tcld (p 0) (128 * (wp t / 4)) 32⟩ ::
    ⟨i + 1, 0, 4, .tcld (p 1) (128 * (wp t / 4) + 32) 32⟩ ::
    ⟨i + 1, 0, 5, .tcld (p 2) (128 * (wp t / 4) + 64) 32⟩ ::
    ⟨i + 1, 0, 6, .tcld (p 3) (128 * (wp t / 4) + 96) 32⟩ ::
    ⟨i + 1, 0, 8, .bar (p 4) (bar_ (wp t)) 64 false⟩ ::
    ⟨i + 1, 0, 9, .tcst (p 5) (128 * (wp t / 4) + 64) 16⟩ ::
    ⟨i + 1, 0, 10, .tcst (p 6) (128 * (wp t / 4) + 80) 16⟩ ::
    ⟨i + 1, 0, 11, .tcst (p 7) (128 * (wp t / 4) + 96) 16⟩ ::
    ⟨i + 1, 0, 12, .tcwait (p 8) true⟩ ::
    ⟨i + 1, 0, 13, .fence .tcBefore⟩ ::
    ⟨i + 1, 0, 14, .arrive (ready (wp t / 4)) 0⟩ ::
    ⟨i + 1, 0, 15, .tcst (p 9) (128 * (wp t / 4) + 112) 16⟩ ::
    ⟨i + 1, 0, 16, .tcwait (p 10) true⟩ ::
    ⟨i + 1, 0, 17, .tcwait (p 11) false⟩ ::
    ⟨i + 1, 0, 18, .fence .tcBefore⟩ ::
    ⟨i + 1, 0, 19, .wbar (p 12)⟩ ::
    ⟨i + 1, 0, 20, .elect (p 13)⟩ ::
    (only (ln t = W.lead (wp t)) [⟨i + 1, 0, 21, .fence .tcBefore⟩, ⟨i + 1, 0, 22, .arrive (tail_ (wp t / 4)) 0⟩] ++ (⟨i + 1, 0, 23, .wait (heeded (wp t / 4)) (odd (v))⟩ :: F))) := by
  unfold soft; simp only [List.append_assoc, List.cons_append, List.nil_append, ↓reduceIte]
theorem soft_next {i j g v : Nat} : soft W (wp t) (ln t) i (j + 1) g v p ++ F = (⟨i + 1, j + 1, 1, .wait (scored (wp t / 4)) (odd (g + 1))⟩ ::
    ⟨i + 1, j + 1, 2, .fence .tcAfter⟩ ::
    ⟨i + 1, j + 1, 3, .tcld (p 0) (128 * (wp t / 4)) 32⟩ ::
    ⟨i + 1, j + 1, 4, .tcld (p 1) (128 * (wp t / 4) + 32) 32⟩ ::
    ⟨i + 1, j + 1, 5, .tcld (p 2) (128 * (wp t / 4) + 64) 32⟩ ::
    ⟨i + 1, j + 1, 6, .tcld (p 3) (128 * (wp t / 4) + 96) 32⟩ ::
    ⟨i + 1, j + 1, 7, .st fun l => scaleAt (wp t / 4) (rowOf (wp t) l)⟩ ::
    ⟨i + 1, j + 1, 8, .bar (p 4) (bar_ (wp t)) 64 false⟩ ::
    ⟨i + 1, j + 1, 9, .tcst (p 5) (128 * (wp t / 4) + 64) 16⟩ ::
    ⟨i + 1, j + 1, 10, .tcst (p 6) (128 * (wp t / 4) + 80) 16⟩ ::
    ⟨i + 1, j + 1, 11, .tcst (p 7) (128 * (wp t / 4) + 96) 16⟩ ::
    ⟨i + 1, j + 1, 12, .tcwait (p 8) true⟩ ::
    ⟨i + 1, j + 1, 13, .fence .tcBefore⟩ ::
    ⟨i + 1, j + 1, 14, .arrive (ready (wp t / 4)) 0⟩ ::
    ⟨i + 1, j + 1, 15, .tcst (p 9) (128 * (wp t / 4) + 112) 16⟩ ::
    ⟨i + 1, j + 1, 16, .tcwait (p 10) true⟩ ::
    ⟨i + 1, j + 1, 17, .tcwait (p 11) false⟩ ::
    ⟨i + 1, j + 1, 18, .fence .tcBefore⟩ ::
    ⟨i + 1, j + 1, 19, .wbar (p 12)⟩ ::
    ⟨i + 1, j + 1, 20, .elect (p 13)⟩ ::
    (only (ln t = W.lead (wp t)) [⟨i + 1, j + 1, 21, .fence .tcBefore⟩, ⟨i + 1, j + 1, 22, .arrive (tail_ (wp t / 4)) 0⟩] ++ (⟨i + 1, j + 1, 23, .wait (heeded (wp t / 4)) (odd (v))⟩ :: F))) := by
  unfold soft; simp only [List.append_assoc, List.cons_append, List.nil_append, ite_eq_right (Nat.succ_ne_zero j)]

theorem part_first (i : Nat) : part0 k q t.1 W (wp t) (ln t) i 0 = ⟨i + 1, 0, 0, .wait (heeded (wp t / 4)) (odd (W.K k q t.1 i + i))⟩ :: soft W (wp t) (ln t) i 0 (W.K k q t.1 i) (W.K k q t.1 i + i + 1) (pick [1468, 1470, 1472, 1474, 1948, 2377, 2386, 2395, 2396, 2408, 2409, 2410, 2412, 2413]) := rfl
theorem part_cut {i j : Nat} (hj : j + 1 ≤ q.cutBy (W.block k t.1 i)) : part0 k q t.1 W (wp t) (ln t) i (j + 1) = soft W (wp t) (ln t) i (j + 1) (W.K k q t.1 i + (j + 1)) (W.K k q t.1 i + (j + 1) + i + 1) (pick [2591, 2593, 2595, 2597, 3076, 3506, 3515, 3524, 3525, 3537, 3538, 3539, 3541, 3542]) :=
  congrArg (soft W (wp t) (ln t) i (j + 1) _ _) (ite_eq_left hj)
theorem part_all {i j : Nat} (hj : q.cutBy (W.block k t.1 i) ≤ j) : part0 k q t.1 W (wp t) (ln t) i (j + 1) = soft W (wp t) (ln t) i (j + 1) (W.K k q t.1 i + (j + 1)) (W.K k q t.1 i + (j + 1) + i + 1) (pick [3720, 3738, 3756, 3774, 3811, 4177, 4186, 4195, 4196, 4208, 4209, 4210, 4212, 4213]) :=
  congrArg (soft W (wp t) (ln t) i (j + 1) _ _) (ite_eq_right (by omega))

theorem run_next {f : Nat → Nat → List Entry} {n j m : Nat} : run f (n + 1) j m ++ F = f j m ++ (run f n (j + 1) (m + mets (f j m)) ++ F) := List.append_assoc ..

section
variable (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8)
include h hW hw

theorem first_ {i L g n m : Nat} {f : Nat → Nat} (hL : L < q.nblocks) (cont : ∀ f m, Go k d q t n 2568 m (([(2392, ind (q.reach L - 1 - q.whole_ L < 1)), (1049, (g + 1) % 2), (2390, wd (q.whole_ L)), (2249, ind (3 < wp t)), (1082, wd (q.reach L - 1)), (1076, wd (q.reach L)), (1045, (g + 1 + i) % 2), (1046, i % 2)] ++ held0 k q t) ++ fr [1047, 1048, 1223, 1686, 2384] f) F) :
    Go k d q t (n + 1140) 1432 m (([(1030, q.tileX L), (1045, (g + 1 + i) % 2), (1046, i % 2), (1049, g % 2)] ++ held0 k q t) ++ fr [1047, 1048] f) (⟨i + 1, 0, 0, .wait (heeded (wp t / 4)) (odd (g + i))⟩ :: (soft W (wp t) (ln t) i 0 g (g + i + 1) (pick [1468, 1470, 1472, 1474, 1948, 2377, 2386, 2395, 2396, 2408, 2409, 2410, 2412, 2413]) ++ F)) := by
  rw [soft_zero]
  exact (first_a h hW hw hL fun _ _ => first_b h hW hw fun _ _ => first_c h hW hw fun _ _ => first_d h hW hw cont).mono (by omega)

theorem cut_ {i L g j c n m : Nat} {f : Nat → Nat} (hc : c < 2 ^ 30) (cont : ∀ f m, Go k d q t n 3697 m (([(3721, ind (((c + 1 : Nat) : Int) ≠ q.reach L - 1 - q.whole_ L)), (1049, (g + 1) % 2), (2395, c + 1), (1045, (g + 1 + i) % 2), (1046, i % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach L - 1)), (2390, wd (q.whole_ L))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384, 2393, 2394, 2396] f) F) :
    Go k d q t (n + 1140) 2573 m (([(1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach L - 1)), (2390, wd (q.whole_ L)), (2395, c)] ++ held0 k q t) ++ fr [1047, 1048, 2384, 2393, 2394, 2396] f) (soft W (wp t) (ln t) i (j + 1) g (g + i + 1) (pick [2591, 2593, 2595, 2597, 3076, 3506, 3515, 3524, 3525, 3537, 3538, 3539, 3541, 3542]) ++ F) := by
  rw [soft_next]
  exact (cut_a h hW hw fun _ _ => cut_b h hW hw fun _ _ => cut_c h hW hw fun _ _ => cut_d h hW hw hc cont).mono (by omega)

theorem all_ {i L g j c n m : Nat} {f : Nat → Nat} (hc : c < 2 ^ 30) (cont : ∀ f m, Go k d q t n 4367 m (([(4590, ind (((c + 1 : Nat) : Int) ≠ min (q.reach L - 1) (q.whole_ L))), (3724, c + 1), (1045, (g + 1 + i) % 2), (1049, (g + 1) % 2), (1046, i % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach L - 1) (q.whole_ L)))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384, 3725] f) F) :
    Go k d q t (n + 1140) 3703 m (([(1045, (g + i) % 2), (1046, i % 2), (1049, g % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach L - 1) (q.whole_ L))), (3724, c)] ++ held0 k q t) ++ fr [1047, 1048, 2384, 3725] f) (soft W (wp t) (ln t) i (j + 1) g (g + i + 1) (pick [3720, 3738, 3756, 3774, 3811, 4177, 4186, 4195, 4196, 4208, 4209, 4210, 4212, 4213]) ++ F) := by
  rw [soft_next]
  exact (all_a h hW hw fun _ _ => all_b h hW hw fun _ _ => all_c h hW hw fun _ _ => all_d h hW hw hc cont).mono (by omega)

set_option maxRecDepth 20000 in
/-- The blocks of keys that no mask cuts, `r + 1` of them still to come. -/
theorem all_loop {i G N : Nat} (cont : ∀ f m, Go k d q t N 4368 m (([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384] f) F) : ∀ (r j c m m0 : Nat) (f : Nat → Nat),
    ((c + r + 1 : Nat) : Int) = min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)) → q.cutBy (W.block k t.1 i) ≤ j → W.K k q t.1 i + (j + 1) + (r + 1) = G →
    Go k d q t (N + 1150 * (r + 1)) 3703 m (([(1045, ((W.K k q t.1 i + (j + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, c)] ++ held0 k q t) ++ fr [1047, 1048, 2384, 3725] f) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  intro r
  induction r with
  | zero =>
    intro j c m m0 f hr hj hG
    have := whole_fits (L := W.block k t.1 i) h
    rw [run_next, part_all hj]
    refine (all_ (n := N + 1) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    subst hG
    exact Go.slim [4590, 3724, 1045, 1049, 1046, 2249, 3722, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384, 3725] [1047, 1048, 1686, 2384] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (j + 1) + 1) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1) + 1) % 2), (2249, ind (3 < wp t))] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (j + 1) + 1) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1) + 1) % 2), (2249, ind (3 < wp t))]) ⟨rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => cont f m
  | succ r ih =>
    intro j c m m0 f hr hj hG
    have := whole_fits (L := W.block k t.1 i) h
    rw [run_next, part_all hj]
    refine (all_ (n := N + 1150 * (r + 1) + 1) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by omega)]; decide) ?_
    exact Go.slim [4590, 3724, 1045, 1049, 1046, 2249, 3722, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384, 3725] [1047, 1048, 2384, 3725] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, (c + 1))] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, (c + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => ih (j + 1) (c + 1) m _ f (by omega) (by omega) (by omega)

/-- Behind the blocks that the mask cuts, `r` blocks still to come. -/
theorem mid {i G N : Nat} (cont : ∀ f m, Go k d q t N 4368 m (([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384] f) F) {r m m0 : Nat} {f : Nat → Nat} (hr : q.cutBy (W.block k t.1 i) + 1 + r = W.n k q t.1 i) (hG : W.K k q t.1 i + W.n k q t.1 i = G) :
    Go k d q t (N + 1150 * r + 5) 3698 m (([(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i)))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384] f) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) r (q.cutBy (W.block k t.1 i) + 1) m0 ++ F) := by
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
    exact Go.slim [3723, 3722, 1045, 1046, 1049, 2249, 1082, 2390, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384] [1047, 1048, 1686, 2384] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t))] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t))]) ⟨rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => cont f m
  · refine Flow.Go.past T rfl rfl rfl (ind_zero hm) ?_
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := f 1686) rfl ?_
    exact Go.slim [3725, 3724, 3723, 3722, 1045, 1046, 1049, 2249, 1082, 2390, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384] [1047, 1048, 2384, 3725] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, 0)] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (q.cutBy (W.block k t.1 i) + 1)) % 2), (2249, ind (3 < wp t)), (3722, wd (min (q.reach (W.block k t.1 i) - 1) (q.whole_ (W.block k t.1 i)))), (3724, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => (all_loop h hW hw cont r (q.cutBy (W.block k t.1 i)) 0 m m0 f (by omega) le_rfl (by omega)).mono (by omega)

set_option maxRecDepth 20000 in
theorem cut_last {i G N : Nat} (cont : ∀ f m, Go k d q t N 4368 m (([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384] f) F) (hG : W.K k q t.1 i + W.n k q t.1 i = G) {r j m m0 : Nat} {f : Nat → Nat}
    (hl : j + 1 = q.cutBy (W.block k t.1 i)) (hn : j + 1 + (r + 1) = W.n k q t.1 i) :
    Go k d q t (N + 1150 * (r + 1) + 10) 2573 m (([(1045, ((W.K k q t.1 i + (j + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, j)] ++ held0 k q t) ++ fr [1047, 1048, 2384, 2393, 2394, 2396] f) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  have h1 := whole_fits (L := W.block k t.1 i) h
  have h2 := reach_fits (L := W.block k t.1 i) h
  have h4 := cutBy_eq (q := q) (L := W.block k t.1 i)
  rw [run_next, part_cut (by omega)]
  refine (cut_ (n := N + 1150 * r + 6) h hW hw (by omega) fun f m => ?_).mono (by omega)
  refine Flow.Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
  have next := fun f m0 => mid (r := r) (m := m) (m0 := m0) (f := f) h hW hw cont (by omega) hG
  rw [← hl] at next
  exact Go.slim [3721, 1049, 2395, 1045, 1046, 2249, 1082, 2390, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384, 2393, 2394, 2396] [1047, 1048, 1686, 2384] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i)))] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => next f _

set_option maxRecDepth 20000 in
/-- The blocks of keys that the mask cuts, and the others behind them. -/
theorem cut_loop {i G N : Nat} (cont : ∀ f m, Go k d q t N 4368 m (([(1045, (G + i) % 2), (1046, i % 2), (1049, G % 2), (2249, ind (3 < wp t))] ++ held0 k q t) ++ fr [1047, 1048, 1686, 2384] f) F) (hG : W.K k q t.1 i + W.n k q t.1 i = G) : ∀ (r j m m0 : Nat) (f : Nat → Nat),
    j + 1 ≤ q.cutBy (W.block k t.1 i) → j + 1 + (r + 1) = W.n k q t.1 i →
    Go k d q t (N + 1150 * (r + 1) + 10) 2573 m (([(1045, ((W.K k q t.1 i + (j + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, j)] ++ held0 k q t) ++ fr [1047, 1048, 2384, 2393, 2394, 2396] f) (run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (r + 1) (j + 1) m0 ++ F) := by
  have T := h.text t
  have h3 : (W.n k q t.1 i : Int) - 1 = _ := cut_whole (q := q) (L := W.block k t.1 i)
  intro r
  induction r with
  | zero => exact fun j m m0 f hj hn => cut_last h hW hw cont hG (by omega) hn
  | succ r ih =>
    intro j m m0 f hj hn
    rcases Nat.eq_or_lt_of_le hj with hl | hl
    · exact cut_last h hW hw cont hG hl hn
    have h1 := whole_fits (L := W.block k t.1 i) h
    have h2 := reach_fits (L := W.block k t.1 i) h
    have h4 := cutBy_eq (q := q) (L := W.block k t.1 i)
    rw [run_next, part_cut hj]
    refine (cut_ (n := N + 1150 * (r + 1) + 11) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one (by omega)]; decide) ?_
    exact Go.slim [3721, 1049, 2395, 1045, 1046, 2249, 1082, 2390, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1686, 2384, 2393, 2394, 2396] [1047, 1048, 2384, 2393, 2394, 2396] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, (j + 1))] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (j + 1 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (j + 1 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, (j + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => ih (j + 1) m _ f hl (by omega)

set_option maxRecDepth 20000 in
/-- One tile. -/
theorem tile_scores {i N m m0 : Nat} {f : Nat → Nat} (hi : i < W.T) (cont : ∀ f m, Go k d q t N 4419 m (([(1046, (i + 1) % 2), (1030, q.tileX (W.block k t.1 (i + 1))), (4601, flagOf (W.resp i)), (1045, ((W.K k q t.1 (i + 1)) + i) % 2), (1049, (W.K k q t.1 (i + 1)) % 2)] ++ held0 k q t) ++ fr [1047, 1048] f) F) :
    Go k d q t (N + 1150 * W.n k q t.1 i + 1210) 1432 m (([(1030, q.tileX (W.block k t.1 i)), (1045, ((W.K k q t.1 i) + 1 + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i) % 2)] ++ held0 k q t) ++ fr [1047, 1048] f) (step0 k q t.1 W (wp t) (ln t) i m0 ++ F) := by
  have T := h.text t
  have h1 := whole_fits (L := W.block k t.1 i) h
  have h2 := reach_fits (L := W.block k t.1 i) h
  have h3 : (W.n k q t.1 i : Int) - 1 = _ := cut_whole (q := q) (L := W.block k t.1 i)
  have h4 := cutBy_eq (q := q) (L := W.block k t.1 i)
  have e : step0 k q t.1 W (wp t) (ln t) i m0 ++ F = run (fun j _ => part0 k q t.1 W (wp t) (ln t) i j) (W.n k q t.1 i) 0 m0 ++ (⟨i + 1, W.n k q t.1 i, 0, .st fun l => scaleAt (wp t / 4) (rowOf (wp t) l)⟩ :: ⟨i + 1, W.n k q t.1 i, 1, .st fun l => maxAt (wp t / 4) (rowOf (wp t) l)⟩ :: ⟨i + 1, W.n k q t.1 i, 2, .bar 4376 (bar_ (wp t)) 64 false⟩ :: ⟨i + 1, W.n k q t.1 i, 3, .wait answered (odd (i + 1))⟩ :: ⟨i + 1, W.n k q t.1 i, 4, .told (W.resp i)⟩ :: ⟨i + 1, W.n k q t.1 i, 5, .fence (.proxy (.sp .shared))⟩ :: ⟨i + 1, W.n k q t.1 i, 6, .arrive noted 0⟩ :: F) := by
    unfold step0 answer; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e]
  have fin_ := fun f m => end_a (N := W.n k q t.1 i) (n := N) (m := m) (f := f) h hW hw hi cont
  obtain ⟨r, hr⟩ : ∃ r, W.n k q t.1 i = r + 1 := ⟨W.n k q t.1 i - 1, by omega⟩
  rw [show ∀ g, run g (W.n k q t.1 i) 0 m0 = run g (r + 1) 0 m0 from fun g => by rw [hr], run_next, part_first]
  refine (first_ (n := N + 1150 * r + 70) h hW hw (hW.block (h.cta t) hi) fun f m => ?_).mono (by omega)
  by_cases hc : q.reach (W.block k t.1 i) - 1 - q.whole_ (W.block k t.1 i) < 1
  · refine Flow.Go.taken T rfl rfl rfl (by rw [ind_one hc]; decide) ?_
    have next := fun f m0 => mid (r := r) (m := m) (m0 := m0) (f := f) h hW hw fin_ (by omega) rfl
    rw [show q.cutBy (W.block k t.1 i) = 0 by omega] at next
    exact Go.slim [2392, 1049, 2390, 2249, 1082, 1076, 1045, 1046, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1223, 1686, 2384] [1047, 1048, 1686, 2384] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (0 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (0 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i)))] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (0 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (0 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => (next f _).mono (by omega)
  · refine Flow.Go.past T rfl rfl rfl (ind_zero hc) ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := _) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := _) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := f 1686) rfl ?_
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact Go.slim [2396, 2395, 2394, 2393, 2392, 1049, 2390, 2249, 1082, 1076, 1045, 1046, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048, 1223, 1686, 2384] [1047, 1048, 2384, 2393, 2394, 2396] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 i + (0 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (0 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, 0)] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 i + (0 + 1)) + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i + (0 + 1)) % 2), (2249, ind (3 < wp t)), (1082, wd (q.reach (W.block k t.1 i) - 1)), (2390, wd (q.whole_ (W.block k t.1 i))), (2395, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => (cut_loop h hW hw fin_ rfl r 0 m _ f (by omega) (by omega)).mono (by omega)

/-- The way out. -/
theorem leave0 {n m : Nat} {b : Regs} (hb : b.lookup 36 = some (wp t)) : Go k d q t (n + 5) 4427 m b [] := by
  have T := h.text t
  refine Go.keep (b' := [(36, wp t)]) ⟨hb, trivial⟩ ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 4 * (wp t / 4)) ((by decide +kernel : ∀ w < 8, AluOp.apply (.and 32) [w, 4294967292] = 4 * (w / 4)) _ hw) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 1) ((by decide +kernel : ∀ w < 8, AluOp.apply (.setp .ne 32 false) [4 * (w / 4), 8] = 1) _ hw) ?_
  exact Flow.Go.taken T rfl rfl rfl (by decide) (Go.exit h rfl rfl)

theorem loop0 : ∀ (r i m m0 : Nat) (f : Nat → Nat), i + (r + 1) = W.T →
    Go k d q t ((1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1)) 1432 m (([(1030, q.tileX (W.block k t.1 i)), (1045, ((W.K k q t.1 i) + 1 + i) % 2), (1046, i % 2), (1049, (W.K k q t.1 i) % 2)] ++ held0 k q t) ++ fr [1047, 1048] f) (run (step0 k q t.1 W (wp t) (ln t)) (r + 1) i m0 ++ fin0 k q t.1 W (wp t)) := by
  have T := h.text t
  intro r
  induction r with
  | zero =>
    intro i m m0 f hi
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run_next]
    refine (tile_scores (N := 20) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.past T rfl rfl rfl (by rw [flagOf_eq hW (by omega)]; exact ind_zero (by omega)) ?_
    unfold fin0; rw [← hi]
    exact Go.slim [1046, 1030, 4601, 1045, 1049, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048] [] rfl (by decide +kernel) (b' := [(1045, ((W.K k q t.1 (i + 1)) + (i + 1) + 1) % 2)] ++ held0 k q t) (Keeps.app (a := [(1045, ((W.K k q t.1 (i + 1)) + (i + 1) + 1) % 2)]) ⟨congrArg some (by omega), trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => (fin_a (n := 5) (z := i + 1) (g := W.K k q t.1 (i + 1)) h hW hw fun f m => leave0 h hW hw rfl).mono (by omega)
  | succ r ih =>
    intro i m m0 f hi
    have hn := World.n_le (k := k) (q := q) (c := t.1) (W := W) i
    rw [run_next, Nat.mul_succ]
    refine (tile_scores (N := (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 1) h hW hw (by omega) fun f m => ?_).mono (by omega)
    refine Flow.Go.taken T rfl rfl rfl (by rw [flagOf_eq hW (by omega), ind_one (by omega)]; decide) ?_
    exact Go.slim [1046, 1030, 4601, 1045, 1049, 0, 4, 5, 17, 18, 19, 23, 24, 25, 26, 27, 30, 36, 119, 136, 1000, 1001, 1002, 1003, 1011, 1012, 1040, 1043, 1044, 1047, 1048] [1047, 1048] rfl (by decide +kernel) (b' := [(1030, q.tileX (W.block k t.1 (i + 1))), (1045, ((W.K k q t.1 (i + 1)) + 1 + (i + 1)) % 2), (1046, (i + 1) % 2), (1049, (W.K k q t.1 (i + 1)) % 2)] ++ held0 k q t) (Keeps.app (a := [(1030, q.tileX (W.block k t.1 (i + 1))), (1045, ((W.K k q t.1 (i + 1)) + 1 + (i + 1)) % 2), (1046, (i + 1) % 2), (1049, (W.K k q t.1 (i + 1)) % 2)]) ⟨rfl, congrArg some (by omega), rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => ih (i + 1) m _ f (by omega)
end

set_option maxRecDepth 20000 in
theorem walk0 {m : Nat} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : wp t < 8) :
    Go k d q t (enough q) 1378 m (base k q t)
      (start0 ++ (run (step0 k q t.1 W (wp t) (ln t)) W.T 0 (m + mets start0) ++ fin0 k q t.1 W (wp t))) := by
  have T := h.text t
  have hT := hW.few
  obtain ⟨r, hr⟩ : ∃ r, W.T = r + 1 := ⟨W.T - 1, by have := hW.pos; omega⟩
  have hE : (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 56 ≤ enough q := by
    unfold enough
    calc _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1) + (6000 * ((q.keys + 127) / 128 + 3)) := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = (6000 * ((q.keys + 127) / 128 + 3)) * (r + 1 + 1) := (Nat.mul_succ _ _).symm
      _ ≤ (6000 * ((q.keys + 127) / 128 + 3)) * (q.nblocks + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  refine Flow.Go.mono ?_ hE
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := 0) ((by decide +kernel : ∀ w < 8, AluOp.apply (.setp .gt 32 true) [w, 7] = 0) _ hw) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.keep (b' := base k q t) (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) ?_
  refine begin0 (n := (1150 * ((q.keys + 127) / 128 + 1) + 1240) * (r + 1) + 2) (f := id) h hW hw fun f m => ?_
  rw [hr]
  exact Go.slim [1049, 1046, 1045, 1044, 1043, 1040, 1030, 1012, 1011, 1003, 1002, 1001, 1000, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 36, 59, 68, 77, 78, 87, 104, 105, 114, 119, 121, 122, 123, 129, 134, 136, 1047, 1048] [1047, 1048] rfl (by decide +kernel) (b' := [(1030, q.tileX (W.block k t.1 0)), (1045, ((W.K k q t.1 0) + 1 + 0) % 2), (1046, 0 % 2), (1049, (W.K k q t.1 0) % 2)] ++ held0 k q t) (Keeps.app (a := [(1030, q.tileX (W.block k t.1 0)), (1045, ((W.K k q t.1 0) + 1 + 0) % 2), (1046, 0 % 2), (1049, (W.K k q t.1 0) % 2)]) ⟨rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f => (loop0 h hW hw r 0 m _ f (by omega)).mono (by omega)
#print axioms walk0
end Lachesis.FA4Causal
