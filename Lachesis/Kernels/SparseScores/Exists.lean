import Kernels.SparseScores.NoHang
import Proofs.Exist.Theorem
import Proofs.Exist.Decoded
import Proofs.Kit.Realizable

/-! # The kernel is safe, and some run of it comes to its end -/

namespace Lachesis.SparseScores.Pf
open Front Flow

variable {k : KLaunch} {d : KDecoded}

theorem safe (h : Setup k d) : (k.prog d).Safe :=
  Prog.safe_of (defined h) ⟨bound h, fun _ hr _ _ he ha _ => admitted h hr he ha⟩ (no_hang h)

/-- Registers that every line that writes them gives one number: the places of the maps, and the count of barrier 8. -/
def fixedRegs : List (Nat × Nat) :=
  [(1976, 384), (9, 2097152), (10, 2359296), (11, 2621440), (12, 2883584), (13, 3145728)] ++
  [(22, 2097152), (26, 2359296), (30, 3145728), (34, 2621440), (38, 2883584), (91, 2621440), (286, 2359296), (290, 2097152), (294, 3145728), (298, 2883584)].flatMap fun (r, n) =>
    [(r, n), (r + 1, 1), (r + 2, paramGeneric + n), (r + 3, paramGeneric + n)]

theorem fixed_ok (h : Setup k d) : Exist.PlacedMaps.mapsAt fixedRegs ([7, 8, 9, 10, 11].map place) d = true := by
  unfold Exist.PlacedMaps.mapsAt
  rw [h.dec.body, h.dec.sregs]
  decide +kernel

theorem maps_ok (h : Setup k d) : Exist.PlacedMaps (k.prog d) :=
  Exist.PlacedMaps.of_mapsAt (fixed_ok h) fun n hn => by
    rw [h.host.maps]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Barrier 0 is all the block's, and barrier 8's count is a register that holds 384. -/
theorem bar_regs : ∀ p < 1848, ∀ b x f, (line p).2 = .bar b x f → (x = .imm 0 ∨ x = .reg 1976) ∧ f = .sync := by
  have : (List.range 1848).all (fun p => match (line p).2 with | .bar _ (.reg r) f => (r == 1976) && (f matches .sync) | .bar _ (.imm n) f => (n == 0) && (f matches .sync) | .bar .. => false | _ => true) = true := by decide +kernel
  intro p hp b x f e
  have h := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [e] at h
  cases x <;> cases f <;> simp at h <;> simp [h]

open private fix_run from Proofs.Kit.Realizable in
/-- On every run such a register holds its number, if it holds one. -/
theorem fixed_run (h : Setup k d) {t : Thread k} {s : State} {rs : List Rec} {r n v : Nat} (hr : Run (env k d t) (env k d t).start rs s) (hn : fixedRegs.lookup r = some n) (hv : s.regs r = some v) : v = n := by
  have low : ∀ r < 3, fixedRegs.lookup r = none := by decide
  have start : ∀ r n, fixedRegs.lookup r = some n → ∀ v, (env k d t).start.regs r = some v → v = n := fun r n hk v hv => by
    rw [h.initial t] at hv
    by_cases hr : r < 3
    · rw [low r hr] at hk; cases hk
    · simp only [List.getElem?_eq_none (show [t.1.val, t.2.val, t.2.val % 32].length ≤ r by simp; omega)] at hv; cases hv
  exact fix_run (t := t) (fixed_ok h) start hr r n hn v hv

theorem counts_ok (h : Setup k d) : Exist.Counts (k.prog d) := by
  intro t u j g b x f _ hc s z rs us _ hj hpc hr hr' hg hg' a a' ha ha'
  have hj' : j < 1848 := by
    have := (List.getElem?_eq_some_iff.1 hc).1
    change _ < d.body.length at this
    rw [h.dec.body] at this; simpa using this
  have hl : line j = (g, .bar b x f) := Option.some.inj ((h.code t (Nat.ble_eq_true_of_le hj')).symm.trans hc)
  obtain ⟨rfl | rfl, -⟩ := bar_regs j hj' b x f (by rw [hl])
  · rw [Option.some.inj (ha.symm.trans ha')]
  · rw [fixed_run h hr (n := 384) (by decide) ha, fixed_run h hr' (n := 384) (by decide) ha']

theorem realizable (h : Setup k d) (hd : decodeKernelText text = .ok d) : Realizable (k.prog d) := by
  refine Exist.realizable_of_safe (Exist.fit_of_decoded hd h.host.cluster h.dec.peers (counts_ok h) ?_ ?_ (maps_ok h)) (safe h)
  · intro t g b n f hm
    change (g, Instr.bar b n f) ∈ d.body at hm
    rw [h.dec.body] at hm
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    exact .inl (bar_regs p (List.mem_range.1 hp) b n f (by rw [e])).2
  · intro p hp a ha
    rw [h.host.maps] at hp
    simp only [SparseScores.five, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases ha <;> dsimp only <;> decide
#print axioms realizable
end Lachesis.SparseScores.Pf
