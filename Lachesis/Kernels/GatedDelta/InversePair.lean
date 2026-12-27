import Kernels.GatedDelta.BlockFair
import Kernels.GatedDelta.InverseResidue
import Kernels.GatedDelta.InverseCheck
import Kernels.GatedDelta.ProductTask

/-! # A pair of chunks in an inverse warp: its walk, its marks and its assumptions -/

namespace Lachesis.GatedDelta.Inverse
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n s m : Nat} {q : Tree}

theorem ok1 (hp : p < 128) (hn : n % 2 = 0) : check1 p i n = true := by
  rw [check1_mod (n' := 2*(n/2%5)) (by omega)]; exact all1 hp (Nat.mod_lt _ (by decide))
theorem ok2 (hp : p < 128) (hn : n % 2 = 0) : check2 p i n = true := by
  rw [check2_mod (n' := 2*(n/2%3)) (by omega)]; exact all2 hp (Nat.mod_lt _ (by decide))
theorem ok3 (hp : p < 128) (hn : n % 2 = 0) : check3 p i n = true := by
  rw [check3_mod (n' := 2*(n/2%15)) (by omega)]; exact all3 hp (Nat.mod_lt _ (by decide))
theorem ok4 (hp : p < 128) (hn : n % 2 = 0) : check4 p i n = true := by
  rw [check4_mod (n' := 2*(n/2%2)) (by omega)]; exact all4 hp (Nat.mod_lt _ (by decide))

/-- The registers at the head of the pair from chunk `n`, over those that the pair leaves alone. -/
def head (p n : Nat) : Regs := fives n n ++ threes n n ++ twos n ++ fixed p
def tail (p n : Nat) : Regs := fives (n+2) (n+2) ++ threes n (n+2) ++ twos (n+2) ++ fixed p

theorem _root_.Lachesis.GatedDelta.Holds.append {F : Nat → Nat} {a b : Regs} : Holds F (a ++ b) ↔ Holds F a ∧ Holds F b := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

theorem _root_.Lachesis.GatedDelta.Holds.keep {F F' : Nat → Nat} {l : Regs} {R : List Nat} (h : Holds F l)
    (hk : ∀ r, (bits1 R 0).testBit r = true → F' r = F r) (sub : ∀ r ∈ keys l, r ∈ R) : Holds F' l := fun x hx =>
  (hk _ (bits1_bit.2 (.inr (sub _ (List.mem_map.2 ⟨x, hx, rfl⟩))))).trans (h x hx)

theorem fixed_keys (p : Nat) : keys (fixed p) = keys (fixed 0) := rfl
theorem fives_keys (g b : Nat) : keys (fives g b) = [293,294,460,459] := rfl
theorem threes_keys (n s : Nat) : keys (threes n s) = [387,386,478] := rfl
theorem twos_keys (w : Nat) : keys (twos w) = [388] := rfl
theorem ones_keys (p : Nat) : keys (ones p) = [775,776] := rfl
theorem byFive_keys (n : Nat) : keys (byFive n) = [780,788,794,800,293,294,460,459] := rfl
theorem byThree_keys (n : Nat) : keys (byThree n) = [806,814,914,981,1086,387,386,478] := rfl
theorem keys_append (a b : Regs) : keys (a ++ b) = keys a ++ keys b := List.map_append

theorem cost_append (a b : List Code) : cost (a ++ b) = cost a + cost b := by simp [cost]
theorem cost_flatMap {f : Nat → List Code} {c : Nat} (h : ∀ a, cost (f a) ≤ c) : ∀ l : List Nat, cost (l.flatMap f) ≤ c * l.length
  | [] => by simp [cost]
  | a :: l => by
    rw [List.flatMap_cons, cost_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (cost_flatMap h l) (h a)
theorem cost_part1 : cost (part1 p i n) ≤ 457 := by
  simp only [part1, powers, cost_append]
  have a : cost (gates p i n) = 34 := rfl
  have b : cost (betas p i n) = 45 := rfl
  have c := cost_flatMap (c := 6) (f := fun k =>
    let c := col p + (1 + k/2) + if 16 ≤ 1 + k/2 then 16 else 0
    .run [598+6*k, 599+6*k, 600+6*k] [] ::
      if c ≤ row p then [.op (601+6*k) (.ld 4 (gate (n+k%2) c) [516+4*k]), .run [602+6*k, 603+6*k] []] else [])
    (fun a => by dsimp only; generalize (if 16 ≤ 1 + a/2 then 16 else 0) = e; split <;> simp [cost, Code.cost]) (List.range 62)
  rw [List.length_range] at c
  rw [a, b]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add ?_ c) _) _) (show 34 + (6 + 6*62) + 45 ≤ 457 by decide)
  split <;> simp [cost, Code.cost]

theorem lookup_nodup {r v : Nat} : ∀ {b : Regs}, (keys b).Nodup → (r, v) ∈ b → b.lookup r = some v
  | x :: b, hd, hm => by
    simp only [keys, List.map_cons, List.nodup_cons] at hd
    rw [show x = (x.1, x.2) from rfl, List.lookup_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have : r ≠ x.1 := by rintro rfl; exact hd.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
      rw [beq_eq_false_iff_ne.2 this]
      exact lookup_nodup hd.2 hm

set_option maxRecDepth 100000 in
theorem cost_part2 : cost (part2 p i n) = 596 := by
  simp only [part2, cost_append]
  rw [show cost (scaled p i n) = 272 by simp only [scaled, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (diagonal p n) = 127 by simp only [diagonal, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (joined p n) = 197 by simp only [joined, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd]]
set_option maxRecDepth 100000 in
theorem cost_kept : cost (kept p i n) = 285 := by simp only [kept, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd]
set_option maxRecDepth 100000 in
theorem cost_weighed : cost (weighed p i n) = 191 := by simp only [weighed, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd]

theorem Walk.masked {a b : Nat} (e : a = b) {F : Nat → Nat} {pc m n : Nat} {q : Tree} (c : Walk (env k d t) n pc m (bank a F) q) :
    Walk (env k d t) n pc m (bank b F) q := e ▸ c

set_option maxRecDepth 100000 in
theorem mask1 (p n : Nat) {free : Regs} (hf : keys free = others) : bits1 (keys (fives n n ++ fixed p)) (bits1 (keys (twos n ++ threes n n)) (bits1 others 0)) =
    bits1 (keys (head p n ++ free)) 0 := by
  simp only [head, keys_append, hf, fixed_keys, fives_keys, threes_keys, twos_keys]; decide +kernel
set_option maxRecDepth 100000 in
theorem mask2 (p n : Nat) : bits1 (keys (threes n n ++ ones p ++ fixed p)) (bits1 (data1 ++ keys (twos n ++ byFive n)) (bits1 others 0)) =
    bits1 (keys (byFive n ++ ones p ++ fixed p)) (bits1 (data1 ++ keys (twos n ++ threes n n)) (bits1 others 0)) := by
  simp only [keys_append, fixed_keys, ones_keys, byFive_keys, threes_keys, twos_keys]; decide +kernel
set_option maxRecDepth 100000 in
theorem mask3 (p n : Nat) : bits1 (keys (byThree n ++ byFive n ++ [(776,1)] ++ fixed p)) (bits1 (data2 ++ keys (twos n)) (bits1 others 0)) =
    bits1 (keys (byThree n ++ [(776,1)] ++ fixed p)) (bits1 (data2 ++ keys (twos n ++ byFive n)) (bits1 others 0)) := by
  simp only [keys_append, fixed_keys, byFive_keys, byThree_keys, twos_keys]; decide +kernel
set_option maxRecDepth 100000 in
theorem mask4 (p n : Nat) : bits1 (keys ([(814,1360)] ++ twos n ++ [(776,1)] ++ fixed p)) (bits1 (data2 ++ keys (fives (n+2) (n+2) ++ threes n (n+2))) (bits1 others 0)) =
    bits1 (keys ([(814,1360)] ++ fives (n+2) (n+2) ++ threes n (n+2) ++ [(776,1)] ++ fixed p)) (bits1 (data2 ++ keys (twos n)) (bits1 others 0)) := by
  simp only [keys_append, fixed_keys, fives_keys, threes_keys, twos_keys]; decide +kernel

theorem Walk.pair (h : Setup k d) (hw : wp t < 4) (hn : n % 2 = 0) {free : Regs} (hf : keys free = others)
    (cont : ∀ m, Walk (env k d t) s 2087 m (tail t.2 n ++ free) q) :
    Walk (env k d t) (s + 1529) 558 m (head t.2 n ++ free)
      (Tree.acts (env k d t) t (Inverse.pair t.2 i n) (fileOf (head t.2 n ++ free)) fun _ => q) := by
  have hp : t.2.val < 128 := by unfold wp at hw; omega
  have at0 : ∀ r v, (head t.2 n ++ free).lookup r = some v → fileOf (head t.2 n ++ free) r = v := fun r v hv => by rw [fileOf, hv]; rfl
  have nodup : (keys (head t.2 n ++ free)).Nodup := by
    simp only [head, keys_append, hf, fixed_keys, fives_keys, threes_keys, twos_keys]; decide +kernel
  have h0 : Holds (fileOf (head t.2 n ++ free)) (head t.2 n ++ free) := fun x hx => at0 _ _ (lookup_nodup nodup hx)
  have m1 := mask1 t.2 n hf
  have m2 := mask2 t.2 n
  have m3 := mask3 t.2 n
  have m4 := mask4 t.2 n
  have c1 := cost_part1 (p := t.2) (i := i) (n := n)
  have c2 := cost_part2 (p := t.2) (i := i) (n := n)
  have c3 := cost_kept (p := t.2) (i := i) (n := n)
  have c4 := cost_weighed (p := t.2) (i := i) (n := n)
  have o1 := ok1 (i := i) hp hn
  have o2 := ok2 (i := i) hp hn
  have o3 := ok3 (i := i) hp hn
  have o4 := ok4 (i := i) hp hn
  unfold check1 at o1
  unfold check2 at o2
  unfold check3 at o3
  unfold check4 at o4
  simp only [Inverse.pair, Tree.acts_append]
  generalize part1 t.2 i n = a1 at *
  generalize part2 t.2 i n = a2 at *
  generalize kept t.2 i n = a3 at *
  generalize weighed t.2 i n = a4 at *
  generalize e1 : bits1 (keys (twos n ++ threes n n)) (bits1 others 0) = D1 at *
  refine Walk.toFile ?_
  generalize fileOf (head t.2 n ++ free) = F0 at *
  refine Go.mono (n := s + cost a4 + cost a3 + cost a2 + cost a1) ?_ (by omega)
  obtain ⟨h0, hfree⟩ := Holds.append.1 h0
  simp only [head, Holds.append] at h0
  obtain ⟨⟨⟨h5, h3⟩, h2⟩, hx⟩ := h0
  have hf0 : Holds F0 free := hfree
  have fre {R : List Nat} : ∀ r ∈ keys free, r ∈ others ++ R := fun r hr => List.mem_append_left _ (hf ▸ hr)
  refine Walk.masked m1 (Walk.piece h o1 (Holds.append.2 ⟨h5, hx⟩) fun F1 g1 k1 => ?_)
  simp only [Holds.append] at g1
  have h3 := h3.keep k1 fun r hr => by rw [keys_append]; simp [hr]
  have h2 := h2.keep k1 fun r hr => by rw [keys_append]; simp [hr]
  have hf1 := hf0.keep k1 fre
  refine Walk.masked m2 (Walk.piece h o2 (by simp only [Holds.append]; exact ⟨⟨h3, g1.1.2⟩, g1.2⟩) fun F2 g2 k2 => ?_)
  simp only [Holds.append] at g2
  have h5 := g1.1.1.keep k2 fun r hr => by rw [keys_append]; simp [hr]
  have h2 := h2.keep k2 fun r hr => by rw [keys_append]; simp [hr]
  have hf2 := hf1.keep k2 fre
  refine Walk.masked m3 (Walk.piece h o3 (by simp only [Holds.append]; exact ⟨⟨⟨g2.1.1, h5⟩, g2.1.2⟩, g2.2⟩) fun F3 g3 k3 => ?_)
  simp only [Holds.append] at g3
  obtain ⟨⟨⟨⟨g814, g5⟩, g3⟩, g776⟩, gx⟩ := g3
  have h2 := h2.keep k3 fun r hr => by simp [hr]
  have hf3 := hf2.keep k3 fre
  refine Walk.masked m4 (Walk.piece h o4 (by simp only [Holds.append]; exact ⟨⟨⟨g814, h2⟩, g776⟩, gx⟩) fun F4 g4 k4 => ?_)
  rw [Holds.append] at g4
  have h5 := g5.keep k4 fun r hr => by rw [keys_append]; simp [hr]
  have h3 := g3.keep k4 fun r hr => by rw [keys_append]; simp [hr]
  have hf4 := hf3.keep k4 fre
  have all : Holds F4 (tail t.2 n ++ free) := by
    simp only [tail, Holds.append]; exact ⟨⟨⟨⟨h5, h3⟩, g4.1⟩, g4.2⟩, hf4⟩
  refine Walk.ofFile (fun r hr => ?_) (fun r v hv => all _ (lookup_mem hv)) (cont _)
  rw [tail] at hr
  simp only [keys_append, List.mem_append, hf] at hr
  simp only [bits1_bit, keys_append, List.mem_append]
  tauto
end Lachesis.GatedDelta.Inverse
#print axioms Lachesis.GatedDelta.Inverse.Walk.pair
