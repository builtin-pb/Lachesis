import Kernels.AllReduceSglOneFence.Kernel
import Kernels.TopkMask.RangeBase

/-! # Where each address lies

A parameter's bytes, an allocation's, and what the multicast address names: the same place in all eight workspaces. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow TopkMask

set_option maxRecDepth 100000

namespace Host

private theorem params_only {d : KDecoded} (h : d = sumK ∨ d = copyK) : (d.V.vars.filter (·.space != .shared)) = d.V.vars ∧ ∀ q ∈ d.V.vars, q.space = .param := by
  have a : [sumK, copyK].all (fun d => decide (d.V.vars.filter (·.space != .shared) = d.V.vars) && d.V.vars.all fun q => decide (q.space = .param)) = true := by decide +kernel
  have a := List.all_eq_true.1 a d (by simpa using h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a
  exact a

private theorem filterMap_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons, h a List.mem_cons_self, List.map_cons, filterMap_all fun b hb => h b (List.mem_cons_of_mem _ hb)]

variable {S : Launches} (H : Host S) (t : S.Thread)
include H

theorem decoded : S.launches[t.1].d = if t.1.val % 24 / 8 = 1 then sumK else copyK := by
  rcases (H.launch t.1).2 with ⟨h, d, -⟩ | ⟨h, d, -⟩ <;> rw [d] <;> simp [h]

theorem admits (κ : Fin S.launches.length) : S.launches[κ].ℓ.Admits S.launches[κ].d := (H.ha.2.1 _ (List.getElem_mem κ.isLt)).2.1

/-- Allocation `a` of a launch. -/
theorem alloc {κ : Fin S.launches.length} {a m b z : Nat} (h : (maps H.C (κ / 24) (κ % 8) (H.size κ))[a]? = some (m, b, z)) :
    (∃ A, S.launches[κ].ℓ.allocs[a]? = some A ∧ A.base = b ∧ A.size = z) ∧ S.launches[κ].memory a = m := by
  have l := (H.launch κ).1
  refine ⟨?_, l.memories a m ?_⟩
  · have e := congrArg (·[a]?) l.held
    simp only [List.getElem?_map, h, Option.map_some] at e
    obtain ⟨A, hA, e⟩ := Option.map_eq_some_iff.1 e
    exact ⟨A, hA, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, h]; rfl

theorem maps_work {j r n q : Nat} (hq : q < 8) : (maps H.C j r n)[q]? = some (q, H.C.work r q, H.C.room) := by
  simp [maps, List.getElem?_append_left, hq]
theorem maps_word {j r n q : Nat} (hq : q < 8) : (maps H.C j r n)[8 + q]? = some (8 + q, H.C.words r q, 128 * H.C.slots) := by
  simp [maps, List.getElem?_append_left, List.getElem?_append_right, hq]
theorem maps_in {j r n : Nat} : (maps H.C j r n)[16]? = some (H.C.input j r, H.C.place (H.C.input j r), n) := by simp [maps]
theorem maps_out {j r n : Nat} : (maps H.C j r n)[17]? = some (H.C.output j r, H.C.place (H.C.output j r), n) := by simp [maps]

theorem memory_multi {κ : Fin S.launches.length} {q : Nat} (hq : q < 8) : S.launches[κ].memory (18 + q) = q := by
  refine (H.launch κ).1.memories _ _ ?_
  rw [List.getElem?_append_right (by simp [maps])]
  simp [maps, hq]

/-- **An allocation's bytes**, `m` elements of `k`. -/
theorem elems {a k m off b z x : Nat} (h : (maps H.C (t.1 / 24) (t.1 % 8) (H.size t.1))[a]? = some (x, b, z)) (hk : 0 < k * m) (al : k * m ∣ b + off) (hi : off + k * m ≤ z) :
    (S.prog.env t).elems (.sp .global) k m (b + off) = some ((List.range m).map fun i => mem t.1 a k (off + i * k)) := by
  obtain ⟨⟨A, hA, rfl, rfl⟩, -⟩ := H.alloc h
  have apart := (H.admits t.1).apart
  obtain ⟨hv, hps⟩ := params_only (d := S.launches[t.1].d) (by rw [H.decoded]; split <;> simp)
  have loc : ∀ al n, (S.prog.env t).locate (.sp .global) al n = (S.launches[t.1].ℓ.allocLoc al n).map fun l => (some t.1.val, l) := fun al n => by
    rw [launch_locate]
    simp only [KLaunch.locate, Vars.locateIn, KDecoded.vars_locate _ (sp := .global) _ (by decide), KDecoded.locate_none hv hps (sp := .global) (by decide) (by decide)]
  have one : ∀ j al, 0 < al → al ∣ A.base + off + j → off + j + al ≤ A.size → (S.prog.env t).locate (.sp .global) al (A.base + off + j) = some (some t.1.val, .heap a (off + j)) := fun j al h0 h1 h2 => by
    rw [loc, allocLoc_eq _ hA (by omega) (by omega) (Nat.mod_eq_zero_of_dvd h1) h0 fun k' A' h' ne => apart k' a A' A h' hA ne]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Loc.heap.injEq]; omega
  rw [elements (f := fun j => (some t.1.val, .heap a (off + j))) (by simpa using one 0 (k * m) hk (by simpa using al) (by omega)) fun j hj => one j 1 (by decide) (one_dvd _) (by omega)]
  simp only [mem, Nat.add_assoc]

/-- **What the multicast address names**: each element's place in each of the eight workspaces. -/
theorem multi {k m off : Nat} (hk : 0 < k * m) (al : k * m ∣ H.C.group (t.1 % 8) + off) (hi : off + k * m ≤ H.C.room) :
    ((S.prog.env t).multi.filterMap fun f => ({ S.prog.env t with locate := fun _ => f } : Env Reg (Option Nat × Loc)).elems (.sp .global) k m (H.C.group (t.1 % 8) + off)) =
      (List.range 8).map fun q => (List.range m).map fun i => mem t.1 (18 + q) k (off + i * k) := by
  have l := (H.launch t.1).1
  have len : S.launches[t.1].ℓ.allocs.length = 18 := by have := congrArg List.length l.held; simpa [maps] using this
  have e : (S.prog.env t).multi = (List.range 8).map fun j al a => if a % al = 0 ∧ H.C.group (t.1 % 8) ≤ a ∧ a < H.C.group (t.1 % 8) + H.C.room then some (some t.1.val, Loc.heap (18 + j) (a - H.C.group (t.1 % 8))) else none := by
    have e : (S.prog.env t).multi = S.launches[t.1].multi.zipIdx.map fun ((b, n), j) al a => if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (some t.1.val, Loc.heap (S.launches[t.1].ℓ.allocs.length + j) (a - b)) else none := by
      simp only [Launches.prog]; split <;> rfl
    rw [e, l.multicast, len]; rfl
  rw [e, List.filterMap_map]
  refine filterMap_all fun q _ => ?_
  dsimp only [Function.comp]
  have one : ∀ j al, 0 < al → al ∣ H.C.group (t.1 % 8) + off + j → off + j + al ≤ H.C.room →
      (if (H.C.group (t.1 % 8) + off + j) % al = 0 ∧ H.C.group (t.1 % 8) ≤ H.C.group (t.1 % 8) + off + j ∧ H.C.group (t.1 % 8) + off + j < H.C.group (t.1 % 8) + H.C.room then
        some (some t.1.val, Loc.heap (18 + q) (H.C.group (t.1 % 8) + off + j - H.C.group (t.1 % 8))) else none) = some (some t.1.val, .heap (18 + q) (off + j)) := fun j al h0 h1 h2 => by
    rw [ite_eq_left ⟨Nat.mod_eq_zero_of_dvd h1, by omega, by omega⟩]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, Loc.heap.injEq]; omega
  rw [elements (f := fun j => (some t.1.val, .heap (18 + q) (off + j))) (by simpa using one 0 (k * m) hk (by simpa using al) (by omega)) fun j hj => one j 1 (by decide) (one_dvd _) (by omega)]
  simp only [mem, Nat.add_assoc]

omit H in
/-- **A parameter's bytes.** -/
theorem param {j w off : Nat} {p : Var} (hp : S.launches[t.1].d.params[j]? = some p)
    (h : S.launches[t.1].d.bytes w w (p.base + off) = some ((List.range w).map fun b => .byte p.name none (off + b))) :
    (S.prog.env t).elems (.sp .param) w 1 (p.base + off) = some [par t.1 (pname t j) w off] := by
  have eq : (S.prog.env t).bytes = ((S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).map (fun l => (some t.1.val, l)) none).bytes := by
    have loc : (S.prog.env t).locate = ((S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).map (fun l => (some t.1.val, l)) none).locate :=
      funext fun w => funext fun al => funext fun n => launch_locate t.2 w al n
    unfold Env.bytes; rw [loc]
  have e : pname t j = p.name := by unfold pname; rw [hp]; rfl
  rw [Env.elems_one, eq, Rename.bytes, (S.launches[t.1].ℓ.kenv S.launches[t.1].d t.2.1 t.2.2).bytes _ _ _ _ h, e]
  simp [par, List.map_map, Function.comp_def]

end Host

/-- The parameters' places in the two texts. -/
theorem sum_params : ∃ p, sumK.params[0]? = some p ∧ p.base = 262144 ∧ p.size = 168 ∧ ∀ off ∈ 8 :: 160 :: (List.range 8).map (24 + 8 * ·),
    sumK.bytes 8 8 (p.base + off) = some ((List.range 8).map fun b => .byte p.name none (off + b)) := by
  have h : (sumK.params[0]?).any (fun p => decide (p.base = 262144 ∧ p.size = 168) && (8 :: 160 :: (List.range 8).map (24 + 8 * ·)).all fun off =>
    decide (sumK.bytes 8 8 (p.base + off) = some ((List.range 8).map fun b => .byte p.name none (off + b)))) = true := by decide +kernel
  obtain ⟨p, hp, h⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨p, hp, h.1.1, h.1.2, h.2⟩

theorem copy_params : ∀ j w b, (j, w, b) ∈ [(0, 8, 262144), (1, 8, 524288), (2, 4, 786432)] → ∃ p, copyK.params[j]? = some p ∧ p.base = b ∧ p.size = w ∧
    copyK.bytes w w (p.base + 0) = some ((List.range w).map fun b => .byte p.name none (0 + b)) := by
  have h : [(0, 8, 262144), (1, 8, 524288), (2, 4, 786432)].all (fun (j, w, b) => (copyK.params[j]?).any fun p => decide (p.base = b ∧ p.size = w ∧
    copyK.bytes w w (p.base + 0) = some ((List.range w).map fun b => .byte p.name none (0 + b)))) = true := by decide +kernel
  intro j w b m
  obtain ⟨p, hp, h⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h _ m)
  exact ⟨p, hp, of_decide_eq_true h⟩

end Lachesis.AllReduceSglOneFence
