import Kernels.TopK.Shm

/-! # Tickets: who adds 1 to a counter is told a number of its own -/

namespace Lachesis.TopK
open Front

theorem chain_answers : ∀ {L : List (AtomOp × Nat × Nat)} {v z : Nat}, Chain v L z → v + L.length < 2 ^ 32 → (∀ x ∈ L, x.1 = .alu (.add 32) ∧ x.2.1 = 1) → L.map (·.2.2) = (List.range L.length).map (v + ·)
  | [], _, _, _, _, _ => rfl
  | (op, a, x) :: L, v, z, ⟨hx, h⟩, hv, hL => by
    obtain ⟨rfl, rfl⟩ : op = .alu (.add 32) ∧ a = 1 := hL _ (.head _)
    simp only [List.length_cons] at hv
    rw [show AtomOp.apply (.alu (.add 32)) v [1] % 2 ^ 32 = v + 1 by change (v + 1) % 2 ^ 32 % 2 ^ 32 = _; omega] at h
    rw [List.map_cons, chain_answers h (by omega) fun x hx => hL x (.tail _ hx), List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [hx]
    exact congrArg _ (List.map_congr_left fun i _ => by simp only [Function.comp]; omega)

theorem tickets {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} {c o : Nat} (hf : Linear M es fin) (hv : Holds4 M c o 0) (C : Finset (Nat × Nat)) (x : Nat → Nat → Nat) (S : Nat → List Nat)
    (hes : ∀ q < 1024, ticksAt (wd c o) (es q) = (S q).map fun i => (.alu (.add 32), 1, x q i)) (hnd : ∀ q, (S q).Nodup) (hC : ∀ q i, (q, i) ∈ C ↔ q < 1024 ∧ i ∈ S q) (hlt : C.card < 2 ^ 32) :
    (∀ p ∈ C, x p.1 p.2 < C.card) ∧ (∀ p ∈ C, ∀ p' ∈ C, x p.1 p.2 = x p'.1 p'.2 → p = p') ∧ ∀ j < C.card, ∃ p ∈ C, x p.1 p.2 = j := by
  obtain ⟨L, hp, hc⟩ := hf (wd c o) 0 (by simp [wd]) (hv.word (by decide))
  let ℓ := (List.range 1024).flatMap fun q => (S q).map fun i => (q, i)
  have hmem (p : Nat × Nat) : p ∈ ℓ ↔ p ∈ C := by
    obtain ⟨q, i⟩ := p
    rw [hC]; simp [ℓ]
  have hℓ : ℓ.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun q _ => (hnd q).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab p h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h3).1.symm
  have hcard : ℓ.length = C.card := by
    rw [← List.toFinset_card_of_nodup hℓ]; congr 1; ext p; rw [List.mem_toFinset, hmem]
  have hticks : ((List.range 1024).flatMap fun t => ticksAt (wd c o) (es t)) = ℓ.map fun p => (.alu (.add 32), 1, x p.1 p.2) := by
    simp only [ℓ, List.map_flatMap, List.map_map]
    exact List.flatMap_congr fun q hq => by rw [hes q (List.mem_range.1 hq)]; rfl
  rw [hticks] at hp
  have hL : L.length = C.card := by rw [hp.length_eq, List.length_map, hcard]
  have ha := chain_answers hc (by omega) fun y hy => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (hp.subset hy); exact ⟨rfl, rfl⟩
  have hperm : (ℓ.map fun p => x p.1 p.2).Perm (List.range C.card) := by
    have h1 := (hp.map (·.2.2)).symm
    rw [ha, hL, List.map_map] at h1
    simpa [Function.comp_def] using h1
  have hinj := List.inj_on_of_nodup_map (hperm.nodup_iff.2 List.nodup_range)
  refine ⟨fun p hp => ?_, fun p hp p' hp' h => hinj ((hmem p).2 hp) ((hmem p').2 hp') h, fun j hj => ?_⟩
  · exact List.mem_range.1 (hperm.subset (List.mem_map.2 ⟨p, (hmem p).2 hp, rfl⟩))
  · obtain ⟨p, hp, h⟩ := List.mem_map.1 (hperm.symm.subset (List.mem_range.2 hj))
    exact ⟨p, (hmem p).1 hp, h⟩
end Lachesis.TopK
