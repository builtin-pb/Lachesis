import Proofs.Exist.Cluster.Arrays
import Mathlib.Data.Nat.Bitwise

/-!
# Tensor Memory on one CTA or a pair

A paired launch has a peer at each rank. Each side names the same rows and columns in its own CTA.
The sides are disjoint, including when the odd CTA issued the work.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Layout

variable {ℓ : KLaunch} {d : KDecoded} {c t u : Nat} {ss : List (Side Loc)}

theorem Frame.peer (geo : Frame ℓ d) (hp : d.paired) (valid : c < ℓ.nctas) :
    ∃ u, peerCta (ℓ.clusters) c = some u ∧ u ≠ c := by
  have even := geo.pairs hp
  let K := ℓ.clusters
  have lt : K.rank c < PTX.vol ℓ.cluster := K.rank_lt geo.tiles c
  have h : K.rank c ^^^ 1 < PTX.vol ℓ.cluster := by
    have := Nat.even_iff.mp even
    by_cases hp : Even (K.rank c)
    · rw [Nat.xor_one_of_even hp]
      have := Nat.even_iff.mp hp
      omega
    · rw [Nat.even_iff] at hp
      have ho : Odd (K.rank c) := ⟨K.rank c / 2,by omega⟩
      rw [Nat.xor_one_of_odd ho]
      omega
  have eq : peerCta K c = some (K.cta c (K.rank c ^^^ 1)) := ite_eq_left h
  exact ⟨_,eq,fun he => Clusters.peer_ne geo.tiles valid (eq.trans (congrArg some he))⟩

/-- On the side for CTA `u` the issuer's cells keep their coordinates.
The shared operand names bytes. -/
structure SideAt (c u : Nat) (b : Side Loc) : Prop where
  cells : ∀ r k, b.tm (.cell c r k) = some (.cell u r k)
  shared : ∀ a w n, b.sh a = some (w,n) → w ≠ .sp .tmem

theorem paired_env (hp : d.paired) :
    (ℓ.env d c t).pair = some (pairOf (ℓ.clusters) c) := ite_eq_left hp

theorem Frame.sides (geo : Frame ℓ d) (hp : d.paired)
    (valid : c < ℓ.nctas) (hs : (ℓ.env d c t).sides = some ss) :
    ∃ a b u v, ss = [a,b] ∧ u ≠ v ∧ SideAt c u a ∧ SideAt c v b := by
  obtain ⟨p,map,ne⟩ := geo.peer hp valid
  simp only [Env.sides,paired_env hp,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hs
  obtain ⟨r,hr,rfl⟩ := hs
  have side : (ℓ.env d c t).side = r % 2 := by simp [Env.side,paired_env hp,hr]
  have sh (a b : Nat) (w : Win) (n : Nat)
      (h : ((ℓ.env d c t).mapa a b).map (.cluster, ·) = some (w,n)) : w ≠ .sp .tmem := by
    obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp h
    rw [← (Prod.mk.inj he).1]; decide
  rcases (show r % 2 = 0 ∨ r % 2 = 1 by omega) with h|h
  · refine ⟨_,_,c,p,rfl,Ne.symm ne,⟨?_,fun _ => sh _ _⟩,⟨?_,fun _ => sh _ _⟩⟩ <;>
      simp [side,h,pairOf,map]
  · refine ⟨_,_,p,c,rfl,ne,⟨?_,fun _ => sh _ _⟩,⟨?_,fun _ => sh _ _⟩⟩ <;>
      simp [side,h,pairOf,map]

theorem Frame.members (geo : Frame ℓ d) (valid : c < ℓ.nctas)
    (hs : (ℓ.env d c t).sides = some ss) (b) (h : b ∈ ss) : ∃ u, SideAt c u b := by
  cases hp : d.paired with
  | false =>
    obtain rfl := Option.some.inj ((ℓ.sides d hp c t).symm.trans hs)
    obtain rfl := List.mem_singleton.mp h
    refine ⟨c,fun _ _ => rfl,?_⟩
    intro a w n hw
    cases hw
    decide
  | true =>
    obtain ⟨_,_,u,v,rfl,_,ha,hb⟩ := geo.sides hp valid hs
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨u,ha⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨v,hb⟩

theorem units_bound {x k} (h : nUnits x = some k) : 0 < k ∧ 32 * k ≤ 512 := by
  unfold nUnits unitCols at h
  split at h
  · rename_i hx
    simp at hx
    obtain rfl := Option.some.inj h
    omega
  · cases h

variable {ls : List Loc} {n : Nat} in
theorem tcCells {sh pk a h} (e : (ℓ.env d c t).tcCells sh pk n a h = some ls) :
    ∀ l ∈ ls, Data (.sp .tmem) l := by
  unfold Env.tcCells at e
  intro l hl
  obtain ⟨i,_,hi⟩ := mapM_mem e l hl
  split at hi
  · exact locate hi
  · cases hi

/-- A cell at a specified CTA. -/
def CellAt (c : Nat) (l : Loc) : Prop := ∃ r k, l = .cell c r k

theorem CellAt.data {l : Loc} (h : CellAt c l) : Data (.sp .tmem) l :=
  show Cell l from ⟨c,h⟩

private theorem at_cell {n : Nat} {l : Loc}
    (h : (ℓ.env d c t).locate (.sp .tmem) 1 n = some l) : CellAt c l := by
  change ℓ.locate d c t (.sp .tmem) 1 n = some l at h
  simp only [KLaunch.locate,Vars.locateIn] at h
  split at h
  · exact ⟨_,_,(Option.some.inj h).symm⟩
  · cases h

variable {ls cs : List Loc} {b : Side Loc}

theorem SideAt.map (side : SideAt c u b) (h : ls.mapM b.tm = some cs)
    (data : ∀ l ∈ ls, CellAt c l) : ∀ l ∈ cs, CellAt u l := by
  intro l hl
  obtain ⟨x,hx,he⟩ := mapM_mem h _ hl
  obtain ⟨r,k,rfl⟩ := data _ hx
  exact ⟨r,k,Option.some.inj (he.symm.trans (side.cells r k))⟩

theorem SideAt.unique (side : SideAt c u b) (h : ls.mapM b.tm = some cs)
    (data : ls.Nodup ∧ ∀ l ∈ ls, CellAt c l) : cs.Nodup ∧ ∀ l ∈ cs, CellAt u l := by
  refine ⟨?_,side.map h data.2⟩
  apply (mapped (p := id) (P := fun _ => True) h (by simpa using data.1) ?_ (by simp)).1
  intro x hx y hy z h1 h2
  obtain ⟨r,k,rfl⟩ := data.2 _ hx
  obtain ⟨s,j,rfl⟩ := data.2 _ hy
  rw [side.cells] at h1 h2
  obtain ⟨_,rfl,rfl⟩ := Loc.cell.inj (Option.some.inj (h1.trans h2.symm))
  rfl

private theorem placed_cell {a r i s j : Nat} (hr : r < 128) (hi : i < 512)
    (hs : s < 128) (hj : j < 512) (e : tmemAt a r i = tmemAt a s j) :
    r = s ∧ i = j := by
  simp only [tmemAt,Nat.add_assoc] at e
  have hmod := Nat.ModEq.add_left_cancel' a (n := 2 ^ 32)
    (a := 2 ^ 16 * r + i) (b := 2 ^ 16 * s + j) e
  simp only [Nat.ModEq,Nat.reducePow] at hmod
  omega

theorem Frame.span (geo : Frame ℓ d) (valid : c < ℓ.nctas) {m n a}
    (h : (ℓ.env d c t).span a m n = some ls) (hm : m ≤ 128) (hn : n ≤ 512) :
    ls.Nodup ∧ ∀ l ∈ ls, CellAt c l := by
  have nd : ((List.range m).flatMap fun r => (List.range n).map (tmemAt a r)).Nodup := by
    apply grid List.nodup_range List.nodup_range
    intro r hr i hi s hs j hj he
    simp only [List.mem_range] at hr hi hs hj
    exact placed_cell (by omega) (by omega) (by omega) (by omega) (not_not.mp he)
  have e := mapped (p := id) (P := CellAt c) h (by simpa using nd)
    (fun _ _ _ _ _ ha hb => geo.injective valid ha hb) (fun _ _ _ hl => at_cell hl)
  exact ⟨e.1,e.2.2⟩

/-- A copy of a `tcgen05.cp` reaches distinct cells of its CTA (`CpShape.lane`). -/
theorem Frame.cpCells (geo : Frame ℓ d) (valid : c < ℓ.nctas) {sh : CpShape} {q a}
    (hq : q ∈ sh.copies)
    (h : (sh.words.map fun (r, j) => tmemAt a (sh.lane q r) j).mapM ((ℓ.env d c t).locate (.sp .tmem) 1) = some ls) :
    ls.Nodup ∧ ∀ l ∈ ls, CellAt c l := by
  simp only [CpShape.copies, List.mem_range] at hq
  have nd : (sh.words.map fun (r, j) => tmemAt a (sh.lane q r) j).Nodup := by
    simp only [CpShape.words, List.map_flatMap, List.map_map]
    apply grid List.nodup_range List.nodup_range
    intro r hr i hi s hs j hj he
    simp only [List.mem_range] at hr hi hs hj
    have hl : sh.lane q r < 128 ∧ sh.lane q s < 128 ∧ i < 512 ∧ j < 512 := by
      cases sh <;> simp only [CpShape.rows, CpShape.cols, CpShape.lane] at hq hr hi hs hj ⊢ <;> omega
    obtain ⟨e, rfl⟩ := placed_cell hl.1 hl.2.2.1 hl.2.1 hl.2.2.2 (not_not.mp he)
    refine ⟨?_, rfl⟩
    cases sh <;> simp only [CpShape.rows, CpShape.lane] at hq hr hs e <;> omega
  have e := mapped (p := id) (P := CellAt c) h (by simpa using nd)
    (fun _ _ _ _ _ ha hb => geo.injective valid ha hb) (fun _ _ _ hl => at_cell hl)
  exact ⟨e.1,e.2.2⟩

theorem Frame.pairSpan (geo : Frame ℓ d) (hp : d.paired)
    (valid : c < ℓ.nctas) (hs : (ℓ.env d c t).sides = some ss)
    {a m n fps} (hm : m ≤ 128) (hn : n ≤ 512)
    (h : (ss.mapM fun s => do (← (ℓ.env d c t).span a m n).mapM s.tm) = some fps) :
    fps.flatten.Nodup ∧ ∀ l ∈ fps.flatten, Data (.sp .tmem) l := by
  obtain ⟨_,_,u,v,rfl,ne,h1,h2⟩ := geo.sides hp valid hs
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨xs,⟨ls,hl,hx⟩,_,⟨ys,⟨ls',hl',hy⟩,_,rfl,rfl⟩,rfl⟩ := h
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  have data := geo.span valid hl hm hn
  obtain ⟨nx,mx⟩ := h1.unique hx data
  obtain ⟨ny,my⟩ := h2.unique hy data
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  refine ⟨List.nodup_append.mpr ⟨nx,ny,?_⟩,fun l hl => ?_⟩
  · intro x hx y hy eq
    subst y
    obtain ⟨_,_,h⟩ := mx _ hx
    obtain ⟨_,_,h'⟩ := my _ hy
    exact ne (Loc.cell.inj (h.symm.trans h')).1
  · exact (List.mem_append.mp hl).elim (fun h => (mx _ h).data) (fun h => (my _ h).data)

/-- In either split layout, the column's half selects the upper or lower 64 lanes.
Every layout assigns distinct cells to distinct elements. -/
private theorem mma_index {x : Mma} {k : Nat} (ho : x.ok k) {r i s j}
    (rr : r < x.m / k) (hi : i < x.n) (rs : s < x.m / k) (hj : j < x.n)
    (he : tmemAt x.d (x.dAt r i k).1 (x.dAt r i k).2 =
      tmemAt x.d (x.dAt s j k).1 (x.dAt s j k).2) : r = s ∧ i = j := by
  have pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at rr)
  have bounds : x.m / k ≤ 128 ∧ x.n ≤ 256 ∧ (x.splitD k → x.m / k = 64 ∧ x.n % 2 = 0) := by
    simp only [Mma.ok, Bool.and_eq_true] at ho
    have form := ho.1.1.2
    split at form
    · rename_i ws
      simp only [Bool.and_eq_true, beq_iff_eq] at form
      simp only [Bool.or_eq_true, beq_iff_eq] at form
      rw [show k = 1 by omega, Nat.div_one]
      omega
    · rename_i plain
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at form
      obtain ⟨⟨⟨⟨⟨⟨⟨_,shape⟩,_⟩,_⟩,low⟩,high⟩,div⟩,_⟩ := form
      refine ⟨?_, high, ?_⟩
      · rcases shape with ⟨h,_⟩ | h <;> rw [h, Nat.mul_div_cancel _ pos] <;> decide
      simp only [Mma.splitD, Bool.or_eq_true, plain, Bool.false_eq_true, or_false, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl,h⟩
      split_ifs at low div <;> omega
  obtain ⟨rows, cols, halves⟩ := bounds
  by_cases special : x.splitD k
  · obtain ⟨h,even⟩ := halves special
    simp only [Mma.dAt,special,ite_true] at he
    have aux (m : Nat) (hm : m < x.n) :
        m / (x.n / 2) < 2 ∧ m % (x.n / 2) < 512 := by
      have pos : 0 < x.n / 2 := by omega
      exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr (by omega),lt_of_lt_of_le (Nat.mod_lt _ pos) (by omega)⟩
    have ⟨bi,ci⟩ := aux i hi
    have ⟨bj,cj⟩ := aux j hj
    obtain ⟨row,col⟩ := placed_cell (by omega) ci (by omega) cj he
    have same : i / (x.n / 2) = j / (x.n / 2) := by omega
    refine ⟨by omega,?_⟩
    have id := Nat.mod_add_div i (x.n / 2)
    rwa [col,same,Nat.mod_add_div,eq_comm] at id
  have bound (r : Nat) (hr : r < x.m / k) : x.dRow r < 128 := by
    have lt : r < 128 := by omega
    simp only [Mma.dRow,beq_iff_eq]
    split
    next h => rw [h] at hr; have := Nat.div_le_self 64 k; omega
    exact lt
  simp only [Mma.dAt,special,Bool.false_eq_true,ite_false] at he
  obtain ⟨row,col⟩ := placed_cell (bound r rr) (by omega) (bound s rs) (by omega) he
  simp only [Mma.dRow] at row
  exact ⟨by split_ifs at row <;> omega,col⟩

private theorem after_side (side : SideAt c u b) {n l}
    (hl : (do b.tm (← (ℓ.env d c t).locate (.sp .tmem) 1 n)) = some l) :
    ∃ r j, (ℓ.env d c t).locate (.sp .tmem) 1 n = some (.cell c r j) ∧ l = .cell u r j := by
  obtain ⟨_,hl,eq⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨r,j,rfl⟩ := at_cell hl
  exact ⟨r,j,hl,Option.some.inj (eq.symm.trans (side.cells _ _))⟩

theorem Frame.mmaCells (geo : Frame ℓ d) (valid : c < ℓ.nctas) (side : SideAt c u b)
    {x : Mma} {k h : Nat} (ho : x.ok k) (hl : (ℓ.env d c t).mmaCells x b.tm k h = some ls) :
    ls.Nodup ∧ ∀ l ∈ ls, Data (.sp .tmem) l := by
  let addr (p : Nat × Nat) := tmemAt x.d (x.dAt p.1 p.2 k).1 (x.dAt p.1 p.2 k).2
  let xs := (x.cells k h).map addr
  have nd : xs.Nodup := by
    refine (Mma.cells_nodup x k h).map_on fun ⟨r,i⟩ hp ⟨s,j⟩ hq he => ?_
    obtain ⟨rr,hi,-⟩ := Mma.mem_cells.1 hp
    obtain ⟨rs,hj,-⟩ := Mma.mem_cells.1 hq
    obtain ⟨rfl,rfl⟩ := mma_index ho rr hi rs hj he
    rfl
  have lookup : (xs.mapM fun n => do b.tm (← (ℓ.env d c t).locate (.sp .tmem) 1 n)) = some ls := by
    unfold xs
    simp only [List.mapM_map]
    exact hl
  have hh := mapped (p := id) (P := CellAt u) lookup (by simpa using nd)
  have inj (m) (_ : m ∈ xs) (n) (_ : n ∈ xs) l
      (hm : (do b.tm (← (ℓ.env d c t).locate (.sp .tmem) 1 m)) = some l)
      (hn : (do b.tm (← (ℓ.env d c t).locate (.sp .tmem) 1 n)) = some l) : id m = id n := by
    obtain ⟨_,_,left,rfl⟩ := after_side side hm
    obtain ⟨_,_,right,eq⟩ := after_side side hn
    obtain ⟨_,rfl,rfl⟩ := Loc.cell.inj eq
    exact geo.injective valid left right
  have data := hh inj (by
    intro _ _ _ hm
    obtain ⟨r,k,_,he⟩ := after_side side hm
    exact ⟨r,k,he⟩)
  exact ⟨data.1,fun _ h => (data.2.2 _ h).data⟩

end Lachesis.Exist.Cluster
