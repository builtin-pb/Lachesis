import Kernels.MoeGemmSecond.NoHang
import Proofs.Exist.Theorem
import Proofs.Exist.Decoded
import Proofs.Kit.Realizable

/-! # The kernel is safe, and some run of it comes to its end -/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

theorem safe (h : Setup k d) : (k.prog d).Safe :=
  Prog.safe_of (defined h) ⟨bound h, fun _ hr _ _ he ha _ => admitted h hr he ha⟩ (no_hang h)

/-- Registers that every line that writes them gives one number: the places of the maps, and the counts of barrier 8. -/
def fixedRegs : List (Nat × Nat) :=
  [(1126, 128), (1166, 128), (1209, 128), (1251, 128), (1294, 128), (1336, 128), (1379, 128), (1422, 128), (1027, 4398049132544), (1026, 4398049132544), (1025, 1), (1024, 2621440), (143, 4398048346112), (142, 4398048346112), (141, 1), (140, 1835008), (139, 4398048083968), (138, 4398048083968), (137, 1), (136, 1572864),
    (135, 4398048870400), (134, 4398048870400), (133, 1), (132, 2359296), (131, 4398048608256), (130, 4398048608256), (129, 1), (128, 2097152), (10, 2621440), (9, 2359296), (8, 2097152), (7, 1835008), (6, 1572864)]

theorem fixed_ok (h : Setup k d) : Exist.PlacedMaps.mapsAt fixedRegs ([Mat.tokens, .weights, .tokenScales, .weightScales, .out].map Mat.place) d = true := by
  unfold Exist.PlacedMaps.mapsAt
  rw [h.dec.body, h.dec.sregs]
  decide +kernel

theorem maps_ok (h : Setup k d) : Exist.PlacedMaps (k.prog d) :=
  Exist.PlacedMaps.of_mapsAt (fixed_ok h) fun n hn => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hn
    have t : Thread k := (⟨0, by rw [h.nctas]; decide⟩, ⟨0, by rw [h.nthreads]; decide⟩)
    have := h.tmap t m
    change k.maps.lookup _ = _ at this
    rw [this]; rfl

/-- Barrier 0 names the whole CTA and barrier 8 takes its count from a register holding 128. -/
theorem bar_regs : ∀ p < 1750, ∀ b x f, (line p).2 = .bar b x f → (x = .imm 0 ∨ ∃ r, x = .reg r ∧ fixedRegs.lookup r = some 128) ∧ f = .sync := by
  have : (List.range 1750).all (fun p => match (line p).2 with | .bar _ (.imm n) f => (n == 0) && (f matches .sync) | .bar _ (.reg r) f => (fixedRegs.lookup r == some 128) && (f matches .sync) | .bar .. => false | _ => true) = true := by decide +kernel
  intro p hp b x f e
  have h := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [e] at h
  cases x <;> cases f <;> simp at h ⊢ <;> exact h

theorem low_free : ∀ r < 4, fixedRegs.lookup r = none := by decide

open private fix_run from Proofs.Kit.Realizable in
/-- On every run such a register holds its number, if it holds one. -/
theorem fixed_run (h : Setup k d) {t : Thread k} {s : State} {rs : List Rec} {r n v : Nat} (hr : Run (env k d t) (env k d t).start rs s) (hn : fixedRegs.lookup r = some n) (hv : s.regs r = some v) : v = n := by
  have start : ∀ r n, fixedRegs.lookup r = some n → ∀ v, (env k d t).start.regs r = some v → v = n := fun r n hk v hv => by
    rw [h.initial t] at hv
    by_cases hr : r < 4
    · rw [low_free r hr] at hk; cases hk
    · simp only [List.getElem?_eq_none (show [t.1.val % 2, t.2.val, t.2.val % 32, t.1.val].length ≤ r by simp; omega)] at hv; cases hv
  exact fix_run (t := t) (fixed_ok h) start hr r n hn v hv

theorem counts_ok (h : Setup k d) : Exist.Counts (k.prog d) := by
  intro t u j g b x f _ hc s z rs us _ hj hpc hr hr' hg hg' a a' ha ha'
  have hj' : j < 1750 := by
    have := (List.getElem?_eq_some_iff.1 hc).1
    change _ < d.body.length at this
    rw [h.dec.body] at this; simpa using this
  have hl : line j = (g, .bar b x f) := Option.some.inj ((h.code t (Nat.ble_eq_true_of_le hj')).symm.trans hc)
  obtain ⟨rfl | ⟨r, rfl, hr0⟩, -⟩ := bar_regs j hj' b x f (by rw [hl])
  · simp [TState.val] at ha ha'; rw [← ha, ← ha']
  · rw [fixed_run h hr hr0 ha, fixed_run h hr' hr0 ha']

theorem realizable (h : Setup k d) (hd : decodeKernelText text = .ok d) : Realizable (k.prog d) := by
  refine Exist.realizable_of_safe (Exist.fit_of_tiled hd ?_ ?_ (counts_ok h) ?_ ?_ (maps_ok h)) (safe h)
  · simp [Clusters.Tiles, KLaunch.clusters, h.host.grid, h.host.cluster]
  · intro _; rw [h.vol]; decide
  · intro t g b n f hm
    change (g, Instr.bar b n f) ∈ d.body at hm
    rw [h.dec.body] at hm
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    exact .inl (bar_regs p (List.mem_range.1 hp) b n f (by rw [e])).2
  · intro p hp a ha
    rw [h.host.maps] at hp
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
    simp only [Mat.map, List.head?_cons, Option.some.injEq] at ha
    subst ha
    change Mat.elem m ≤ 16; cases m <;> decide
#print axioms realizable
end Lachesis.MoeGemmSecond
