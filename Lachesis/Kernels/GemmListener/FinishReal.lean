import Kernels.GemmListener.Host
import Proofs.Exist.Theorem
import Proofs.Exist.Decoded
import Proofs.Kit.Realizable

/-! # If the kernel is safe, some run of it comes to its end

The library's theorem (`Proofs/Exist`) covers all that the text has: Tensor Memory of a pair, barriers with `arrive` and `sync`, and requests for a square, which its run answers with no. It asks that all lanes bring one count to a barrier and that each copy's map is one of the host's; both numbers are in registers that hold one value on every path.
-/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded}

/-- Registers that every line that writes them gives one number: the places of the maps, and the counts of the barriers. -/
def fixedRegs : List (Nat × Nat) :=
  [(10, 262144), (306, 262144), (307, 1), (308, 4398046773248), (309, 4398046773248), (310, 4398046773376), (311, 4398046773632), (906, 262144), (907, 1), (908, 4398046773248), (909, 4398046773248), (910, 4398046774912),
    (663, 160), (877, 160), (1075, 128), (1231, 128), (1236, 128), (1352, 128), (1358, 128), (1474, 128), (1480, 128), (1600, 128), (1608, 128)]

theorem fixed_ok (h : Setup k d) : Exist.PlacedMaps.mapsAt fixedRegs [place 128, place 384, place 1664] d = true := by
  unfold Exist.PlacedMaps.mapsAt
  rw [h.dec.body, h.dec.sregs]
  decide +kernel

theorem maps_ok (h : Setup k d) : Exist.PlacedMaps (k.prog d) :=
  .of_mapsAt (fixed_ok h) fun n hn => by rw [h.host.maps]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl <;> rfl

/-- A barrier's count is in such a register, and no barrier reduces. -/
theorem bar_regs : ∀ p < 1952, ∀ b x f, (text.line p).2 = .bar b x f → (∃ r n, x = .reg r ∧ fixedRegs.lookup r = some n) ∧ (f = .sync ∨ f = .arrive) := by
  have : (List.range 1952).all (fun p => match (text.line p).2 with | .bar _ (.reg r) f => (fixedRegs.lookup r).isSome && (f matches .sync | .arrive) | .bar .. => false | _ => true) = true := by decide +kernel
  intro p hp b x f e
  have h := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [e] at h
  cases x <;> simp only [Bool.and_eq_true, reduceCtorEq, Bool.false_eq_true] at h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h.1
  exact ⟨⟨_, n, rfl, hn⟩, by cases f <;> simp at h ⊢⟩

open private fix_run from Proofs.Kit.Realizable in
/-- On every run such a register holds its number, if it holds one. -/
theorem fixed_run (h : Setup k d) {t : Thread k} {s : TState Nat} {rs : List (StepOut Loc)} {r n v : Nat} (hr : Run (env k d t) (env k d t).start rs s) (hn : fixedRegs.lookup r = some n) (hv : s.regs r = some v) : v = n := by
  refine fix_run (t := t) (fixed_ok h) (fun r n hk v hv => ?_) hr r n hn v hv
  rw [h.initial t] at hv
  dsimp only at hv
  by_cases hr : r < 10
  · rw [(show ∀ r < 10, fixedRegs.lookup r = none by decide) r hr] at hk; cases hk
  · rw [List.getElem?_eq_none (show [t.2.val, rk k t.1, cx k t.1, cx k t.1 % 2, cy k t.1 % 2, 0, cy k t.1, 0, k.grid.1, k.grid.2.1].length ≤ r from Nat.le_of_not_lt hr)] at hv; cases hv

theorem counts_ok (h : Setup k d) : Exist.Counts (k.prog d) := by
  intro t u j g b x f _ hc s z rs us _ hj hpc hr hr' hg hg' a a' ha ha'
  have hj' : j < 1952 := h.length t ▸ (List.getElem?_eq_some_iff.1 hc).1
  have hl : text.line j = (g, .bar b x f) := Option.some.inj ((h.code t (Nat.ble_eq_true_of_le hj')).symm.trans hc)
  obtain ⟨⟨r, n, rfl, hn⟩, -⟩ := bar_regs j hj' b x f (by rw [hl])
  exact congrArg (· % 2 ^ 32) ((fixed_run h hr hn ha).trans (fixed_run h hr' hn ha').symm)

theorem realizable_of (h : Setup k d) (hd : decodeKernelText text = .ok d) (hs : (k.prog d).Safe) : Realizable (k.prog d) := by
  refine Exist.realizable_of_safe (Exist.fit_of_tiled hd h.tiles (fun _ => by rw [h.vol]; decide) (counts_ok h) ?_ ?_ (maps_ok h)) hs
  · intro t g b n f hm
    change (g, Instr.bar b n f) ∈ d.body at hm
    rw [h.dec.body] at hm
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    exact (bar_regs p (List.mem_range.1 hp) b n f (by rw [e])).2
  · intro p hp a ha
    rw [h.host.maps] at hp
    simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ha <;> exact Nat.le_of_ble_eq_true rfl

end Lachesis.GemmListener
