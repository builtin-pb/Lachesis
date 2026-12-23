import Proofs.Kit.Barriers.Continue.Tiles

/-! # Map bounds for every signed coordinate of a packed row -/

namespace Lachesis.Flow.Barriers.Tiles
open Front Exec.Protocol

def Layout.Packed (layout : Layout) (m : Tmap) :=
  m.axes.length = layout.dimensions ∧
  (∀ a ∈ m.axes.head?, a.box * a.stride = 128) ∧ (∀ a ∈ m.axes, a.step = 1) ∧
  128 * (m.axes.tail.map Axis.box).prod = layout.bytes ∧ m.im2col = none ∧ (m.Ok → m.pack = 1)

theorem Layout.Packed.unpadded {layout : Layout} {m : Tmap} (h : layout.Packed m) (ok : m.Ok) : m.pad = 0 := by
  cases eq : m.axes.head? with
  | none => have := ok.2.2.2.2; simp [eq] at this
  | some a => exact ok.unpadded eq (by rw [h.2.1 a eq]; decide)

def Layout.Supplied (layout : Layout) (ℓ : KLaunch) :=
  ∀ addr ∈ layout.descriptors, ∃ m, ℓ.maps.lookup addr = some m ∧ layout.Packed m ∧
    ∀ cs sh ps, m.bytes cs sh = some ps → ∀ p ∈ ps, ∀ n, p.1 = some n → (ℓ.allocLoc 1 n).isSome

variable {ℓ : KLaunch} {d : KDecoded} {layout : Layout} {m : Tmap}
  {p sh addr c t n al : Nat} {tail : List Int} {axes : List Axis} {x : Var}

theorem admitted (ha : ℓ.Admits d) (h : ℓ.maps.lookup addr = some m) :
    m.Ok ∧ (ℓ.allocLoc 16 m.base).isSome := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
  have ok := ha.2.2.2.2.2.2.2.2.1 (addr,m) (by rw [eq]; simp)
  exact ⟨ok.1,Tmap.allocated ok.2.2⟩

theorem global (ok : (ℓ.allocLoc al n).isSome) :
    ((ℓ.env d c t).locate (.sp .global) al n).isSome := by
  change (ℓ.locate d c t (.sp .global) al n).isSome
  simp only [KLaunch.locate]
  split <;> first | rfl | exact ok

private theorem aligned (ok : axes.all fun a => a.stride % 16 = 0) :
    ((tail.zip axes).map fun p => p.1 * (p.2.stride : Int)).sum % 16 = 0 := by
  induction axes generalizing tail with
  | nil => simp
  | cons a as ih =>
    cases tail with
    | nil => simp
    | cons z zs =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
      have str : (a.stride : Int) % 16 = 0 := by omega
      have h := ih (tail := zs) ok.2
      have mul : z * (a.stride : Int) % 16 = 0 := by rw [Int.mul_emod,str]; simp
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons]
      omega

theorem bytes (valid : m.Ok) (base : (ℓ.allocLoc 16 m.base).isSome)
    (packed : layout.Packed m) (size : tail.length+1 = layout.dimensions)
    (aligned_ : toInt 32 p % 16 = 0) (pos : sh % 128 = 0) :
    ∃ ps, m.bytes (toInt 32 p::tail) sh = some ps ∧
      (ps.map Prod.snd).Perm ((List.range layout.bytes).map (sh + ·)) := by
  have hb : m.base%16 = 0 := by
    by_contra h
    simp [KLaunch.allocLoc,h] at base
  have pad := packed.unpadded valid
  obtain ⟨len,width,unit,extent,-,pack⟩ := packed
  have align := aligned (tail := tail) (axes := m.axes.tail) (List.all_eq_true.mpr fun a ha =>
    decide_eq_true (Tmap.sixteen (of_decide_eq_true (List.all_eq_true.mp valid.2.2.1 a ha)).2))
  obtain ⟨a,as,ha⟩ : ∃ a as, m.axes = a::as := by
    cases eq : m.axes with
    | nil => rw [eq,List.length_nil] at len; omega
    | cons => exact ⟨_,_,rfl⟩
  have hs : ((m.base : Int) +
      (((toInt 32 p::tail).zip m.axes).map fun p => p.1 * (p.2.stride : Int)).sum) % 16 = 0 := by
    have mul : toInt 32 p * (a.stride : Int) % 16 = 0 := by rw [Int.mul_emod,aligned_]; simp
    simp only [ha,List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons] at align ⊢
    omega
  have first : m.axes.head? = some a := by rw [ha]; rfl
  have eq : (m.bytes (toInt 32 p::tail) sh).isSome := by
    have n : (toInt 32 p::tail).length = m.axes.length := size.trans len.symm
    simp only [Tmap.bytes,first,pack valid,Nat.cast_one,Int.emod_one,Int.ediv_one,List.modifyHead_cons]
    simp [valid,n,hs,pad,guard,Option.pure_def]
  obtain ⟨ps,yes⟩ := Option.isSome_iff_exists.mp eq
  exact ⟨ps,yes,by rw [←extent]; exact Tmap.packed_rows yes pos width unit⟩

theorem base (h : Footprints.Holds x d ℓ) (good : fits x sh n) :
    ((ℓ.env d c t).locate (.sp .shared) 128 sh).isSome := by
  simp only [fits,Footprints.fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  rw [Footprints.locate h (.inl rfl) (by omega) (by omega) (by omega) (by tauto) (by tauto)]
  rfl

theorem portion {j : Nat} (h : Footprints.Holds x d ℓ) (good : fits x sh n)
    (mem : j ∈ (List.range n).map (sh + ·)) :
    ((ℓ.env d c t).locate (.sp .shared) 1 j).isSome := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  rw [List.mem_range] at hk
  simp only [fits,Footprints.fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  rw [Footprints.locate h (.inl rfl) (by omega) (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)]
  rfl

theorem local_rank (shape : ℓ.cluster = (1,1,1)) (bound : n < PTX.ctaSharedWindow) :
    (ℓ.env d c t).rank n = some 0 := by
  have h : (ℓ.env d c t).mapa n 0 = some n := by
    rw [KLaunch.mapa_one shape]
    simp [mapaOf,Nat.div_eq_of_lt bound,Nat.mod_eq_of_lt bound]
  unfold Env.rank
  rw [show 32 = 31+1 by decide,List.range_succ_eq_map]
  exact List.find?_cons_of_pos (by simp [h])

end Lachesis.Flow.Barriers.Tiles
