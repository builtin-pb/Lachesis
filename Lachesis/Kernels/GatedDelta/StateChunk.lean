import Kernels.GatedDelta.StateResidue
import Kernels.GatedDelta.StateCheck
import Kernels.GatedDelta.InversePair

/-! # A chunk in the state's warps: its walk -/

namespace Lachesis.GatedDelta

open Flow in
theorem Holds.still {F F' : Nat → Nat} {l : Regs} {R : List Nat} (h : Holds F l)
    (hk : ∀ r, (bits1 R 0).testBit r = true → F' r = F r) (l0 : Regs) (e : keys l = keys l0)
    (sub : (keys l0).all (fun r => R.contains r) = true) : Holds F' l :=
  h.keep hk fun r hr => by simpa using List.all_eq_true.1 sub r (e ▸ hr)

namespace State
open Front Flow
open Inverse (keys_append lookup_nodup cost_append)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n s m : Nat} {q : Tree}

/-- The registers at the head of chunk `n` of task `i`, over those that the chunk leaves alone. -/
def head (p i n : Nat) : Regs := here n ++ gates n ++ turns i n ++ vals n ++ outs n ++ fixed p
def tail (p i n : Nat) : Regs := gates (n+1) ++ turns i (n+1) ++ vals (n+1) ++ outs (n+1) ++ fixed p

/-- The thread's number among the four warps. -/
def seat (t : Thread k) : Nat := t.2 - 128

theorem seat_warp (hw : 4 ≤ wp t ∧ wp t < 8) : seat t < 128 ∧ wp t = 4 + seat t/32 ∧ ln t = seat t%32 ∧ t.2.val = 128 + seat t := by
  unfold seat wp ln at *; omega

set_option maxRecDepth 100000 in
theorem cost_chunk : cost (chunk p i n) ≤ 1296 := by
  have : cost (returned p i n) ≤ 4 := by unfold returned; split <;> exact Nat.le_of_ble_eq_true rfl
  simp only [chunk, cost_append]
  rw [show cost (enter p i n) = 13 by simp only [enter, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (rounded p i n) = 407 by simp only [rounded, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (decays p i n) = 74 by simp only [decays, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (values p i n) = 21 by simp only [values, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (residual p i n) = 342 by simp only [residual, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (corrected p i n) = 280 by simp only [corrected, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (room p i n) = 9 by simp only [room, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd],
    show cost (stored p i n) = 146 by simp only [stored, cost, List.map, Code.cost, List.length_range', List.sum_cons, List.sum_nil, Nat.reduceAdd]]
  omega

theorem head_keys (p i n : Nat) : keys (head p i n) = keys (head 0 0 0) := rfl
theorem mask_head {free : Regs} (hf : keys free = others) : bits1 (keys (head p i n ++ free)) 0 = mask 0 := by
  rw [keys_append, hf, head_keys]; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem Walk.chunk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) {free : Regs} (hf : keys free = others)
    (cont : ∀ m, Walk (env k d t) s 3739 m (tail (seat t) i n ++ free) q) (m : Nat) :
    Walk (env k d t) (s + 1296) 2443 m (head (seat t) i n ++ free)
      (Tree.acts (env k d t) t (State.chunk (seat t) i n) (fileOf (head (seat t) i n ++ free)) fun _ => q) := by
  obtain ⟨hp, ew, el, -⟩ := seat_warp hw
  have nodup : (keys (head (seat t) i n ++ free)).Nodup := by
    rw [keys_append, hf, head_keys]; decide +kernel
  have h0 : Holds (fileOf (head (seat t) i n ++ free)) (head (seat t) i n ++ free) := fun x hx => by
    rw [fileOf, lookup_nodup nodup hx]; rfl
  have m0 := mask_head (p := seat t) (i := i) (n := n) hf
  have c := cost_chunk (p := seat t) (i := i) (n := n)
  generalize seat t = p at *
  have o1 : check1 p i n = true := by rw [check1_mod (n' := n%10) (by omega)]; exact all1 hp (Nat.mod_lt _ (by decide))
  have o2 : check2 p i n = true := by rw [check2_mod (n' := (n+i)%2) (by omega)]; exact all2 hp (Nat.mod_lt _ (by decide))
  have o3 : check3 p i n = true := by rw [check3_mod (n' := n%5) (by omega)]; exact all3 hp (Nat.mod_lt _ (by decide))
  have o4 : check4 p i n = true := by rw [check4_mod (n' := n%6) (by omega)]; exact all4 hp (Nat.mod_lt _ (by decide))
  have o5 : check5 p i n = true := by rw [check5_mod (n' := 0)]; exact all5 hp (by decide)
  have o6 : check6 p i n = true := by rw [check6_mod (n' := n%3) (by omega)]; exact all6 hp (Nat.mod_lt _ (by decide))
  have o7 : check7 p i n = true := by rw [check7_mod (n' := 0)]; exact all7 hp (by decide)
  have o8 : check8 p i n = true := by rw [check8_mod (n' := n%4) (by omega)]; exact all8 hp (Nat.mod_lt _ (by decide))
  have o9 : check9 p i n = true := by rw [check9_mod (n' := n%2) (by omega)]; exact all9 hp (Nat.mod_lt _ (by decide))
  unfold check1 at o1
  unfold check2 at o2
  unfold check3 at o3
  unfold check4 at o4
  unfold check5 at o5
  unfold check6 at o6
  unfold check7 at o7
  unfold check8 at o8
  unfold check9 at o9
  rw [← ew, ← el] at o1 o2 o3 o4 o5 o6 o7 o8 o9
  simp only [State.chunk, cost_append] at c
  simp only [State.chunk, Tree.acts_append]
  generalize enter p i n = a1 at *
  generalize rounded p i n = a2 at *
  generalize decays p i n = a3 at *
  generalize values p i n = a4 at *
  generalize residual p i n = a5 at *
  generalize returned p i n = a6 at *
  generalize corrected p i n = a7 at *
  generalize room p i n = a8 at *
  generalize stored p i n = a9 at *
  refine Walk.toFile ?_
  rw [m0]
  generalize fileOf (head p i n ++ free) = F0 at *
  refine Go.mono (n := s + cost a9 + cost a8 + cost a7 + cost a6 + cost a5 + cost a4 + cost a3 + cost a2 + cost a1) ?_ (by omega)
  obtain ⟨h0, fr⟩ := Holds.append.1 h0
  simp only [head, Holds.append] at h0
  obtain ⟨⟨⟨⟨⟨hh, g⟩, c⟩, v⟩, w⟩, x⟩ := h0
  have hg : Holds F0 [(2634,n%5)] := fun y hy => hh y (List.mem_cons.2 (.inl (List.mem_singleton.1 hy)))
  have hv : Holds F0 [(2635,n%3)] := fun y hy => hh y (.tail _ (List.mem_cons.2 (.inl (List.mem_singleton.1 hy))))
  have hw : Holds F0 [(2633,n%2)] := fun y hy => hh y (.tail _ (.tail _ hy))
  have free0 : keys free = keys (others.map fun r => (r,0)) := by rw [hf]; decide +kernel
  clear hh
  refine Walk.part h o1 (Holds.append.2 ⟨Holds.append (a := [_]).2 ⟨hg, g⟩, x⟩) fun F1 g1 k1 => ?_
  simp only [Holds.append] at g1
  obtain ⟨⟨g, l⟩, r⟩ := g1
  have c := c.still k1 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k1 (vals 0) rfl (by decide +kernel)
  have w := w.still k1 (outs 0) rfl (by decide +kernel)
  have hv := hv.still k1 ([(2635,0)]) rfl (by decide +kernel)
  have hw := hw.still k1 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k1 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k1 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  refine Walk.part h o2 (Holds.append.2 ⟨c, x⟩) fun F2 g2 k2 => ?_
  obtain ⟨c, o⟩ := Holds.append.1 g2
  have g := g.still k2 (gates 0) rfl (by decide +kernel)
  have v := v.still k2 (vals 0) rfl (by decide +kernel)
  have w := w.still k2 (outs 0) rfl (by decide +kernel)
  have hv := hv.still k2 ([(2635,0)]) rfl (by decide +kernel)
  have hw := hw.still k2 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k2 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k2 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have l := l.still k2 (lead 0) rfl (by decide +kernel)
  have r := r.still k2 (ring 0) rfl (by decide +kernel)
  refine Walk.part h o3 (Holds.append.2 ⟨Holds.append.2 ⟨r, o⟩, x⟩) fun F3 g3 k3 => ?_
  have g := g.still k3 (gates 0) rfl (by decide +kernel)
  have c := c.still k3 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k3 (vals 0) rfl (by decide +kernel)
  have w := w.still k3 (outs 0) rfl (by decide +kernel)
  have hv := hv.still k3 ([(2635,0)]) rfl (by decide +kernel)
  have hw := hw.still k3 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k3 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k3 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have l := l.still k3 (lead 0) rfl (by decide +kernel)
  have o := o.still k3 ([(3128,0)]) rfl (by decide +kernel)
  refine Walk.part h o4 (Holds.append.2 ⟨Holds.append (a := [_]).2 ⟨hv, v⟩, x⟩) fun F4 g4 k4 => ?_
  obtain ⟨v, e⟩ := Holds.append.1 g4
  obtain ⟨e, z⟩ := Holds.append (a := [_]).1 e
  have g := g.still k4 (gates 0) rfl (by decide +kernel)
  have c := c.still k4 (turns 0 0) rfl (by decide +kernel)
  have w := w.still k4 (outs 0) rfl (by decide +kernel)
  have hw := hw.still k4 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k4 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k4 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have l := l.still k4 (lead 0) rfl (by decide +kernel)
  have o := o.still k4 ([(3128,0)]) rfl (by decide +kernel)
  refine Walk.part h o5 (Holds.append.2 ⟨o, x⟩) fun F5 g5 k5 => ?_
  have g := g.still k5 (gates 0) rfl (by decide +kernel)
  have c := c.still k5 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k5 (vals 0) rfl (by decide +kernel)
  have w := w.still k5 (outs 0) rfl (by decide +kernel)
  have hw := hw.still k5 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k5 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k5 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have l := l.still k5 (lead 0) rfl (by decide +kernel)
  have e := e.still k5 ([(3415,0)]) rfl (by decide +kernel)
  have z := z.still k5 ([(3439,0)]) rfl (by decide +kernel)
  refine Walk.part h o6 (Holds.append.2 ⟨Holds.append.2 ⟨l, e⟩, x⟩) fun F6 g6 k6 => ?_
  have g := g.still k6 (gates 0) rfl (by decide +kernel)
  have c := c.still k6 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k6 (vals 0) rfl (by decide +kernel)
  have w := w.still k6 (outs 0) rfl (by decide +kernel)
  have hw := hw.still k6 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k6 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k6 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have z := z.still k6 ([(3439,0)]) rfl (by decide +kernel)
  refine Walk.part h o7 x fun F7 o k7 => ?_
  have g := g.still k7 (gates 0) rfl (by decide +kernel)
  have c := c.still k7 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k7 (vals 0) rfl (by decide +kernel)
  have w := w.still k7 (outs 0) rfl (by decide +kernel)
  have hw := hw.still k7 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k7 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k7 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have z := z.still k7 ([(3439,0)]) rfl (by decide +kernel)
  refine Walk.part h o8 (Holds.append.2 ⟨Holds.append (a := [_]).2 ⟨hw, w⟩, x⟩) fun F8 g8 k8 => ?_
  obtain ⟨w, e⟩ := Holds.append.1 g8
  have g := g.still k8 (gates 0) rfl (by decide +kernel)
  have c := c.still k8 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k8 (vals 0) rfl (by decide +kernel)
  have hw := hw.still k8 ([(2633,0)]) rfl (by decide +kernel)
  have x := x.still k8 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k8 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have z := z.still k8 ([(3439,0)]) rfl (by decide +kernel)
  have o := o.still k8 ([(4202,0)]) rfl (by decide +kernel)
  refine Walk.part h o9 (Holds.append.2 ⟨Holds.append (a := [_]).2 ⟨hw, Holds.append (a := [_]).2 ⟨z, Holds.append (a := [_]).2 ⟨o, e⟩⟩⟩, x⟩) fun F9 g9 k9 => ?_
  have g := g.still k9 (gates 0) rfl (by decide +kernel)
  have c := c.still k9 (turns 0 0) rfl (by decide +kernel)
  have v := v.still k9 (vals 0) rfl (by decide +kernel)
  have w := w.still k9 (outs 0) rfl (by decide +kernel)
  have x := x.still k9 (fixed 0) rfl (by decide +kernel)
  have fr := fr.still k9 ((others.map fun r => (r,0))) free0 (by decide +kernel)
  have all : Holds F9 (tail p i n ++ free) := by
    simp only [tail, Holds.append]; exact ⟨⟨⟨⟨⟨g, c⟩, v⟩, w⟩, x⟩, fr⟩
  refine Walk.ofFile (fun r hr => ?_) (fun r v hv => all _ (lookup_mem hv)) (cont _)
  rw [keys_append, hf, show keys (tail p i n) = keys (tail 0 0 0) from rfl] at hr
  exact List.all_eq_true.1 (show ((keys (tail 0 0 0) ++ others).all fun r => (mask 9).testBit r) = true by decide +kernel) r hr
end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.Walk.chunk
