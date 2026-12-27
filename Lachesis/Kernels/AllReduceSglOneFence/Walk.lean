import Kernels.AllReduceSglOneFence.Rules
import Proofs.Kit.ReduceTotal

/-! # The lines that move the numbers: a round's two, and a copy's two -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow

variable {S : Launches} {t : S.Thread} {line : Nat → Flow.Line} {N n pc m lo a x off : Nat} {b : Regs} {s s' : Script (Option Nat × Loc)} {R : Answer → Script (Option Nat × Loc)}
    {p : Src Nat} {g : Nat}

private theorem picked (κ off : Nat) (o : Reduction) (v : Told) (p' : Pick) (x : Nat) :
    ((List.range 8).all fun i => o.gives (((tiles κ 2 8 off).zipIdx.filter (·.1.2 = i)).map fun (_, j) => (v.own j).loaded 2 (p'.num j)) (bits x (8 * 2 * i) (8 * 2))) = true ↔
      ∀ i < 8, o.gives ((List.range 8).map fun q => (v.own (8 * q + i)).loaded 2 (p'.num (8 * q + i))) (bits x (16 * i) 16) = true := by
  simp only [List.all_eq_true, List.mem_range]
  refine forall₂_congr fun i hi => ?_
  interval_cases i <;> rfl

open Classical in
private theorem gather_step {d : Nat} (H : Host S) (h : OfText (S.prog.env t) line N 0) (ha : opd 0 b p = some (H.C.group (t.1 % 8) + off))
    (al : 16 ∣ H.C.group (t.1 % 8) + off) (hi : off + 16 ≤ H.C.room) (o : Reduction) {z : State} (hz : Flow.At (fun _ => True) z pc m b) (v p') :
    Instr.step (S.prog.env t) z v p' (.multimem 2 8 p (.ldReduce .weak o d)) =
      if ∀ i < 8, o.gives ((List.range 8).map fun q => (v.own (8 * q + i)).loaded 2 (p'.num (8 * q + i))) (bits (sums (v, p')) (16 * i) 16) = true
        then some (gather t.1 off (v, p'), (z.set d (sums (v, p'))).adv) else none := by
  simp only [Instr.step, hz.kn.opd h ha, H.multi t (k := 2) (m := 8) (by decide) al hi, Option.bind_eq_bind, Option.bind_some]
  have e : ((List.range 8).map fun q => (List.range 8).map fun i => mem t.1 (18 + q) 2 (off + i * 2)).flatMap (·.zipIdx) = tiles t.1 2 8 off := rfl
  have l : (tiles t.1 2 8 off).length = 64 := rfl
  have ne : tiles t.1 2 8 off ≠ [] := fun h => by rw [h] at l; cases l
  rw [e, l]
  simp only [guard, ite_eq_left ne, Option.pure_def, Option.bind_some, ← picked t.1 off]
  by_cases c : ((List.range 8).all fun i => o.gives (((tiles t.1 2 8 off).zipIdx.filter (·.1.2 = i)).map fun (_, j) => (v.own j).loaded 2 (p'.num j)) (bits (sums (v, p')) (8 * 2 * i) (8 * 2))) = true
  · rw [ite_eq_left c]; exact (congrArg (Option.bind · _) (ite_eq_left c)).trans rfl
  · rw [ite_eq_right c]; exact (congrArg (Option.bind · _) (ite_eq_right c)).trans rfl

/-- `m` numbers of 16 bits, all `n`. -/
private def same (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => n + 2 ^ 16 * same n m
private theorem same_lt {x : Nat} (h : x < 2 ^ 16) : ∀ m, same x m < 2 ^ (16 * m)
  | 0 => by simp [same]
  | m + 1 => by have := same_lt h m; rw [same, Nat.mul_succ, pow_add]; omega
private theorem same_bits {x : Nat} (h : x < 2 ^ 16) : ∀ {m i}, i < m → bits (same x m) (16 * i) 16 = x
  | m + 1, 0, _ => by simp only [bits, same]; omega
  | m + 1, i + 1, hi => by
    refine Eq.trans ?_ (same_bits h (Nat.lt_of_succ_lt_succ hi))
    rw [bits, bits, same, Nat.mul_succ, Nat.add_comm (16 * i), pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]

theorem gathers {d : Nat} (H : Host S) (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true)
    (hc : line pc = (none, .multimem 2 8 p (.ldReduce .weak (.sum Float.bf16 Float.f32) d))) (ha : opd 0 b p = some (H.C.group (t.1 % 8) + off))
    (al : 16 ∣ H.C.group (t.1 % 8) + off) (hi : off + 16 ≤ H.C.room) (hl : lo ≤ a)
    (hs : ∀ o, s o = (a, gather t.1 off (o a)) :: R (o a) o) (cont : ∀ w, Walk t n (pc + 1) m ((d, sums w) :: b) (a + 1) (R w)) : Walk t (n + 1) pc m b lo s := by
  classical
  have step := fun z (hz : Flow.At (fun _ => True) z pc m b) v p' => gather_step (d := d) H h ha al hi (.sum Float.bf16 Float.f32) hz v p'
  refine Go.step h live hc (fun z hz => ?_) ?_
  · obtain ⟨n, hn, gives⟩ := Reduction.exists_gives (o := .sum Float.bf16 Float.f32) (k := 2) (xs := List.replicate 8 0) (by decide) (by simp) (by simp)
    refine ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, ⟨fun j => if j = 64 then same n 8 else 0, fun _ _ _ => none⟩, ?_⟩
    rw [step z hz, ite_eq_left]
    · exact ⟨_, _, rfl⟩
    · intro i hi
      have e : bits (sums (⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, ⟨fun j => if j = 64 then same n 8 else 0, fun _ _ _ => none⟩)) (16 * i) 16 = n := by
        change bits (same n 8 % 2 ^ 128) _ _ = n
        rw [Nat.mod_eq_of_lt (same_lt hn 8), same_bits hn hi]
      refine (congrArg₂ (fun a b => Reduction.gives _ a b = true) ?_ e).mpr gives
      interval_cases i <;> rfl
  · rintro z r y hz ⟨v, p', hy⟩ -
    rw [step z hz] at hy
    split at hy <;> rename_i ok <;> cases hy
    have hm := (hz.set d (sums (v, p'))).next
    rw [hm.mt]
    exact .inl ⟨some a, _, _, _, _, Script.did (v, p') hl (fun _ _ _ => ok) fun o ho => by rw [hs, ho], hm, cont (v, p')⟩

theorem scatters {X : Nat} (H : Host S) (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true)
    (hc : line pc = (none, .multimem 4 4 p (.st .weak (.reg x)))) (ha : opd 0 b p = some (H.C.group (t.1 % 8) + off)) (hx : b.lookup x = some X)
    (al : 16 ∣ H.C.group (t.1 % 8) + off) (hi : off + 16 ≤ H.C.room) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = (a, scatter t.1 off X) :: s' o) (cont : Walk t n (pc + 1) m b (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  refine act (f := fun _ => scatter t.1 off X) (regs := fun _ => b) (R := fun _ => s') h live hc (fun z hz v p' => ⟨_, ?_, hz.next⟩) hl (fair hg) hs fun _ => cont
  have e : z.val (S.prog.env t) (.reg x) = some X := hz.kn hx
  simp only [Instr.step, hz.kn.opd h ha, e, H.multi t (k := 4) (m := 4) (by decide) al hi, Option.bind_eq_bind, Option.bind_some]
  have e : ((List.range 8).map fun q => (List.range 4).map fun i => mem t.1 (18 + q) 4 (off + i * 4)).flatMap (·.zipIdx) = tiles t.1 4 4 off := rfl
  have l : (tiles t.1 4 4 off).length = 32 := rfl
  have ne : tiles t.1 4 4 off ≠ [] := fun h => by rw [h] at l; cases l
  rw [e]
  simp only [guard, ite_eq_left ne, Option.pure_def, Option.bind_some]
  rfl

/-- A copy's 32 bytes. -/
theorem fetches {k : Nat} {A : Nat} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, Instr.ld .weak (.sp .global) 8 [15, 16, 17, 18] p))
    (ha : opd 0 b p = some A) (el : (S.prog.env t).elems (.sp .global) 8 4 A = some ((List.range 4).map fun i => mem t.1 k 8 (off + i * 8))) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = (a, fetch t.1 k off (o a)) :: R (o a) o)
    (cont : ∀ w : Answer, Walk t n (pc + 1) m ((18, (w.1.own 3).loaded 8 (w.2.num 3)) :: (17, (w.1.own 2).loaded 8 (w.2.num 2)) :: (16, (w.1.own 1).loaded 8 (w.2.num 1)) :: (15, (w.1.own 0).loaded 8 (w.2.num 0)) :: b) (a + 1) (R w)) :
    Walk t (n + 1) pc m b lo s := by
  refine act (f := fetch t.1 k off) (regs := fun w => (18, (w.1.own 3).loaded 8 (w.2.num 3)) :: (17, (w.1.own 2).loaded 8 (w.2.num 2)) :: (16, (w.1.own 1).loaded 8 (w.2.num 1)) :: (15, (w.1.own 0).loaded 8 (w.2.num 0)) :: b)
    h live hc (fun z hz v p' => ⟨_, ?_, ((((hz.set _ _).set _ _).set _ _).set _ _).next⟩) hl (fair hg) hs cont
  simp only [Instr.step, loadStep, hz.kn.opd h ha, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, el, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem puts {k : Nat} {A : Nat} {w : Answer} (h : OfText (S.prog.env t) line N 0) (live : Nat.blt pc N = true) (hc : line pc = (none, .st .weak (.sp .global) 8 p [.reg 15, .reg 16, .reg 17, .reg 18]))
    (ha : opd 0 b p = some A) (hv : vals 0 b [.reg 15, .reg 16, .reg 17, .reg 18] = some ((List.range 4).map fun i => (w.1.own i).loaded 8 (w.2.num i)))
    (el : (S.prog.env t).elems (.sp .global) 8 4 A = some ((List.range 4).map fun i => mem t.1 k 8 (off + i * 8))) (hl : lo ≤ a) (hg : a < 400 ∨ far ≤ a ∨ a % 2 = 1)
    (hs : ∀ o, s o = (a, put t.1 k off w) :: s' o) (cont : Walk t n (pc + 1) m b (a + 1) s') : Walk t (n + 1) pc m b lo s := by
  refine act (f := fun _ => put t.1 k off w) (regs := fun _ => b) (R := fun _ => s') h live hc (fun z hz v p' => ⟨_, ?_, hz.next⟩) hl (fair hg) hs fun _ => cont
  simp only [Instr.step, hz.kn.opd h ha, hz.kn.opds h hv, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, el, Option.bind_eq_bind, Option.bind_some]
  rfl

end Lachesis.AllReduceSglOneFence
