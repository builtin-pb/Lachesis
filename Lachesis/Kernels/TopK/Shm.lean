import Kernels.TopK.B1

/-! # Words of a block's shared memory -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The word at byte `o` of block `c`'s shared memory. -/
def wd (c o : Nat) : Fp := (List.range 4).map fun j => sr c (o + j)

theorem sr_inj {c o o' : Nat} (h : sr c o = sr c o') : o = o' := by unfold sr at h; cases h; rfl
theorem wd_get {c o i : Nat} {l : Loc} (h : (wd c o)[i]? = some l) : i < 4 ∧ l = sr c (o + i) := by
  unfold wd at h
  rw [List.getElem?_map] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
  simp at h1 h2; subst h2; exact ⟨h1, rfl⟩
theorem wd_mem {c o : Nat} {l : Loc} : l ∈ wd c o ↔ ∃ j < 4, l = sr c (o + j) := by
  unfold wd; simp only [List.mem_map, List.mem_range, eq_comm]
theorem wd_nodup {c o : Nat} : (wd c o).Nodup := by
  unfold wd
  refine List.Nodup.map (fun a b h => ?_) List.nodup_range
  have := sr_inj h; omega
theorem wd_disj {c o o' : Nat} (h : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Disj (wd c o) (wd c o') := fun l h1 h2 => by
  obtain ⟨i, hi, rfl⟩ := wd_mem.1 h1
  obtain ⟨j, hj, h3⟩ := wd_mem.1 h2
  have := sr_inj h3; omega
theorem wd_inj {c o o' : Nat} (h : wd c o = wd c o') : o = o' := by
  have : sr c (o + 0) ∈ wd c o := wd_mem.2 ⟨0, by omega, rfl⟩
  have h2 : sr c (o' + 0) ∈ wd c o' := wd_mem.2 ⟨0, by omega, rfl⟩
  rw [h] at this
  rw [← h] at h2
  obtain ⟨i, _, h3⟩ := wd_mem.1 this
  obtain ⟨j, _, h4⟩ := wd_mem.1 h2
  have := sr_inj h3; have := sr_inj h4; omega
theorem wd_own {ρ c o : Nat} {l : Loc} (h : l ∈ wd c o) : Own0 k ρ c l := by
  obtain ⟨j, _, rfl⟩ := wd_mem.1 h; exact .inl ⟨_, _, _, rfl⟩

/-- The word at `o` holds `v`. -/
def Holds4 (M : Mem) (c o v : Nat) : Prop := ∀ j < 4, M (sr c (o + j)) = .num (v / 256 ^ j % 256)

theorem Holds4.word {M : Mem} {c o v : Nat} (h : Holds4 M c o v) (hv : v < 2 ^ 32) {ps : List Fp} : M.word ps (wd c o) = some v := by
  unfold Mem.word wd
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, h0, h1, h2, h3, Cell.get]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.foldr_cons, List.foldr_nil, Option.some.injEq]
  norm_num; omega
theorem Holds4.same {M M' : Mem} {c o v : Nat} (h : Holds4 M c o v) (hs : ∀ l ∈ wd c o, M' l = M l) : Holds4 M' c o v := fun j hj => by
  rw [hs _ (wd_mem.2 ⟨j, hj, rfl⟩)]; exact h j hj

section
variable (h : Setup k d) (t : Thread k) (hr : rk k t.1 = 0)
include h hr
theorem win0 : win k t = 0 := by unfold win; rw [hr, Nat.zero_mul]
theorem elems_wd {m a o : Nat} (ha : a = 1280 + o) (h2 : o + 4 * m ≤ 156416) (h3 : m = 1 ∨ m = 2 ∨ m = 4) (h4 : o % (4 * m) = 0) :
    (env k d t).elems (.sp .shared) 4 m a = some ((List.range m).map fun i => wd t.1 (o + 4 * i)) := by
  rw [h.elems_sr t (o := o) (by rw [win0 h t hr]; omega) h2 (by rcases h3 with rfl | rfl | rfl <;> rfl) h4 (by omega)]
  simp only [wd, Nat.mul_comm 4]
theorem bytes_wd {a o : Nat} (ha : a = 1280 + o) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) :
    (env k d t).bytes (.sp .shared) 4 4 a = some (wd t.1 o) :=
  h.bytes_sr t (o := o) (by rw [win0 h t hr]; omega) h2 rfl h4 (by omega)
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}
include h hρ

theorem rk0 : rk k (th h (blk h hρ 0) q).1 = 0 := blk_rk h hρ (by decide)

theorem Lw.stS {a o : Nat} {vs : List Nat} {K : List Nat → Tree} (ha : a = 1280 + o) (h2 : o + 4 * vs.length ≤ 156416) (h3 : vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 4) (h4 : o % (4 * vs.length) = 0)
    (hK : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ (List.range vs.length).map fun i => .put (wd (blk h hρ 0) (o + 4 * i)) (vs.getD i 0 % 2 ^ 32)) (K [])) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.st (.sp .shared) 4 a vs) K) := by
  refine .st (elems_wd h (th h (blk h hρ 0) q) (rk0 h hρ) ha h2 h3 h4) ?_ ?_
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hij => wd_disj (by omega)
  · convert hK using 3
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp at h1 h2
    simp [List.getElem?_eq_getElem h2]
    rfl

theorem Lw.ldS {a o m : Nat} {x : Nat → Nat} {K : List Nat → Tree} (ha : a = 1280 + o) (h2 : o + 4 * m ≤ 156416) (h3 : m = 1 ∨ m = 2 ∨ m = 4) (h4 : o % (4 * m) = 0)
    (hx : ∀ i < m, Holds4 M (blk h hρ 0) (o + 4 * i) (x i) ∧ x i < 2 ^ 32) (hr : ∀ i < m, ∀ l ∈ wd (blk h hρ 0) (o + 4 * i), rd q l ∧ ∀ y ∈ es, l ∉ y.locs)
    (hK : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (K ((List.range m).map x))) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.ld (.sp .shared) 4 m a) K) := by
  refine .ld (elems_wd h (th h (blk h hρ 0) q) (rk0 h hρ) ha h2 h3 h4) (vs := (List.range m).map x) ?_ (fun fp hf l hl => ?_) hK
  · rw [List.mapM_map]
    exact mapM_some fun i hi => (hx i (List.mem_range.1 hi)).1.word (hx i (List.mem_range.1 hi)).2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    exact hr i (List.mem_range.1 hi) l hl

theorem Lw.atomS {a o v : Nat} {op : AtomOp} {K : List Nat → Tree} (ha : a = 1280 + o) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0) (hv : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) o x)
    (hK : ∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ [.tick (wd (blk h hρ 0) o) op (v % 2 ^ 32) x]) (K [x])) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (.act (.atom op a v) K) := by
  refine .atom (bytes_wd h (th h (blk h hρ 0) q) (rk0 h hρ) ha h2 h4) ?_ hK
  obtain ⟨x, hx, hv⟩ := hv
  rw [show ((th h (blk h hρ 0) q).1 : Nat) = blk h hρ 0 from rfl, hv.word hx]; rfl

/-- Value-free: what a store and an atomic change. -/
theorem st_into {R : Loc → Prop} {a o : Nat} {vs : List Nat} (ha : a = 1280 + o) (h2 : o + 4 * vs.length ≤ 156416) (h3 : vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 4) (h4 : o % (4 * vs.length) = 0)
    (hR : ∀ i < vs.length, ∀ l ∈ wd (blk h hρ 0) (o + 4 * i), R l) : (Act.st (.sp .shared) 4 a vs).into (env k d (th h (blk h hρ 0) q)) R := by
  intro fps he fp hf l hl
  rw [elems_wd h (th h (blk h hρ 0) q) (rk0 h hρ) ha h2 h3 h4] at he
  cases he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  exact hR i (List.mem_range.1 hi) l hl
theorem atom_into {R : Loc → Prop} {a o v : Nat} {op : AtomOp} (ha : a = 1280 + o) (h2 : o + 4 ≤ 156416) (h4 : o % 4 = 0)
    (hR : ∀ l ∈ wd (blk h hρ 0) o, R l) : (Act.atom op a v).into (env k d (th h (blk h hρ 0) q)) R := by
  intro fp he l hl
  rw [bytes_wd h (th h (blk h hρ 0) q) (rk0 h hρ) ha h2 h4] at he
  cases he; exact hR l hl
end
end Lachesis.TopK
