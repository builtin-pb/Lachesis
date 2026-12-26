import Kernels.FA4Causal.Laws

/-! # Who uses Tensor Memory, when: the table

The scores of half `u` and block of keys `g = K t + j` are 8 products of warp 12's leading lane into columns `128 u` on; the four warps of the half load them, lane by lane its row, and store the probabilities into columns `128 u + 64` on; 8 products more read these and add to the sums, columns `256 + 128 u` on; warps 8 to 11 load the sums and store them again where a scale is below 1, and load them at the tile's end.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l : Nat}

/-! ## Places -/

theorem K_sum {t t' : Nat} (h : t ≤ t') : W.K k q c t ≤ W.K k q c t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
theorem K_le {t t' : Nat} (h : t < t') : W.K k q c t + W.n k q c t ≤ W.K k q c t' := K_sum (k := k) (q := q) (c := c) (W := W) h
theorem K_eq {t t' j j' : Nat} (h : W.K k q c t + j = W.K k q c t' + j') (hj : j < W.n k q c t) (hj' : j' < W.n k q c t') : t = t' ∧ j = j' := by
  rcases Nat.lt_trichotomy t t' with h1 | rfl | h1
  · have := K_le (k := k) (q := q) (c := c) (W := W) h1; omega
  · exact ⟨rfl, by omega⟩
  · have := K_le (k := k) (q := q) (c := c) (W := W) h1; omega
/-- The same, of blocks counted from 1. -/
theorem K_eq1 {t t' j j' : Nat} (h : W.K k q c t + j = W.K k q c t' + j') (hj : 1 ≤ j ∧ j ≤ W.n k q c t) (hj' : 1 ≤ j' ∧ j' ≤ W.n k q c t') : t = t' ∧ j = j' := by
  rcases Nat.lt_trichotomy t t' with h1 | rfl | h1
  · have := K_le (k := k) (q := q) (c := c) (W := W) h1; omega
  · exact ⟨rfl, by omega⟩
  · have := K_le (k := k) (q := q) (c := c) (W := W) h1; omega
/-- The same, a tile being counted beside its blocks. -/
theorem K_eq2 {t t' j j' : Nat} (h : W.K k q c t + t + j = W.K k q c t' + t' + j') (hj : j ≤ W.n k q c t) (hj' : j' ≤ W.n k q c t') : t = t' ∧ j = j' := by
  rcases Nat.lt_trichotomy t t' with h1 | rfl | h1
  · have := K_le (k := k) (q := q) (c := c) (W := W) h1; omega
  · exact ⟨rfl, by omega⟩
  · have := K_le (k := k) (q := q) (c := c) (W := W) h1; omega

/-! ## The table -/

/-- Where the eight products of the scores of half `u` begin in part `j`; where the sums' do. -/
def sAt (j u : Nat) : Nat := if j = 0 then 10 + 20 * u else 24 + 31 * u
def mAt (k : KLaunch) (q : Call) (c : Nat) (W : World) (t j u : Nat) : Nat := if j < W.n k q c t then 2 + 32 * u else 6 + 20 * u

/-- The entries that work on Tensor Memory. -/
inductive TcU (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) : Entry → Prop
  | scores {t j u i} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (hj : j < W.n k q c t) (hu : u < 2) (hi : i < 8) : TcU k q c W w l ⟨t + 1, j, sAt j u + i, .scores u (2 * (W.K k q c t + j) % 3) i⟩
  | sums {t j u i} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ W.n k q c t) (hu : u < 2) (hi : i < 8) :
      TcU k q c W w l ⟨t + 1, j, mAt k q c W t j u + if i < 6 then 6 + i else 8 + i, .sums u ((2 * (W.K k q c t + j) - 1) % 3) i (decide (i ≠ 0) || decide (j ≠ 1))⟩
  | ld {t j i p} (hw : w < 8) (ht : t < W.T) (hj : j < W.n k q c t) (hi : i < 4) : TcU k q c W w l ⟨t + 1, j, 3 + i, .tcld p (128 * (w / 4) + 32 * i) 32⟩
  | st {t j i p} (hw : w < 8) (ht : t < W.T) (hj : j < W.n k q c t) (hi : i < 4) : TcU k q c W w l ⟨t + 1, j, if i < 3 then 9 + i else 15, .tcst p (128 * (w / 4) + 64 + 16 * i) 16⟩
  | ald {t j u i p p2 p3} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j < W.n k q c t) (hu : u < 2) (hi : i < 8)
      (hs : (⟨t + 1, j, 50 * u + 4, .fence .tcAfter⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t + 1, j, 50 * u + 25, .tcwait p2 true⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t + 1, j, 50 * u + 26, .tcwait p3 false⟩ : Entry) ∈ prog k q c W w l) :
      TcU k q c W w l ⟨t + 1, j, 50 * u + 5 + 2 * i, .tcld p (256 + 128 * u + 16 * i) 16⟩
  | ast {t j u i p p2 p3} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j < W.n k q c t) (hu : u < 2) (hi : i < 8)
      (hs : (⟨t + 1, j, 50 * u + 4, .fence .tcAfter⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t + 1, j, 50 * u + 25, .tcwait p2 true⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t + 1, j, 50 * u + 26, .tcwait p3 false⟩ : Entry) ∈ prog k q c W w l) :
      TcU k q c W w l ⟨t + 1, j, 50 * u + 5 + 2 * i + 1, .tcst p (256 + 128 * u + 16 * i) 16⟩
  | out {t u i p} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) (hi : i < 8) : TcU k q c W w l ⟨t + 1, W.n k q c t, 50 * u + 7 + 3 * i, .tcld p (256 + 128 * u + 16 * i) 16⟩

/-- The rest that touches the cells, the allocator or barrier 2. -/
def Rarely (W : World) (w l : Nat) (x : Entry) : Prop := match x.act with
  | .alloc _ => w = 12 ∧ x.place = (0, 30, 0)
  | .dealloc _ => w = 12 ∧ x.place = (W.T + 1, 0, 2)
  | .relinq _ => w = 12 ∧ x.place = (W.T + 1, 0, 0)
  | .bar _ b n ws => b = 2 → n = 416 ∧ (x.place = (0, 30, 1) ∧ ws = true ∨ x.t = W.T + 1 ∧ (w < 12 → x.s = 1) ∧ (w = 12 → x.place = (W.T + 1, 0, 1) ∧ ws = true))
  | _ => True

def isTc : Act → Bool | .scores .. | .sums .. | .tcld .. | .tcst .. => true | _ => false
structure TcAll (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (x : Entry) : Prop where
  at_ : isTc x.act = true → TcU k q c W w l x
theorem TcAll.none {x : Entry} (h : isTc x.act = false) : TcAll k q c W w l x := ⟨fun h' => by rw [h] at h'; cases h'⟩
theorem TcAll.of {x x' : Entry} (h : TcU k q c W w l x') (e : x' = x) : TcAll k q c W w l x := ⟨fun _ => e ▸ h⟩

set_option maxHeartbeats 1000000 in
theorem rarely (hw : w < 16) : Each (Rarely W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals first | trivial | exact fun h => (by cases h)
  · intro h; unfold start0; each
    all_goals first | trivial | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · intro h h'; unfold start8; each
    all_goals first | trivial | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · intro h; unfold start12; each
    all_goals first | trivial | exact ⟨h, rfl⟩ | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · intro t _ m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals first | trivial | exact fun h => absurd h (bar_ne (by omega)).2 | exact absurd ‹bar_ _ = 2› (bar_ne (by omega)).2
    · unfold step8 part8 scale_ again layOut answer; each
      all_goals first | trivial | exact fun h => absurd h (bar_ne (by omega)).2 | exact absurd ‹bar_ _ = 2› (bar_ne (by omega)).2
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals trivial
    · unfold step13 answer; each
      all_goals trivial
    · unfold step14 part14 bring bringQ answer; each
      all_goals trivial
    · unfold step15 answer; each
      all_goals trivial
  · unfold fin; split_ifs with h1 h2 h3
    · unfold fin0; each
      all_goals first | trivial | exact fun _ => ⟨rfl, .inr ⟨rfl, fun _ => rfl, by omega⟩⟩
    · unfold fin8; each
      all_goals first | trivial | exact fun _ => ⟨rfl, .inr ⟨rfl, fun _ => rfl, by omega⟩⟩
    · unfold fin12; each
      all_goals first | trivial | exact ⟨h3, rfl⟩ | exact fun _ => ⟨rfl, .inr ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
    · unfold fin14; each
      all_goals trivial
    · exact .nil

/-! ## The table is all: warps 8 to 11 -/

/-- An entry of a run is in one of its parts, and that part's others are in the run. -/
theorem run_part {f : Nat → Nat → List Entry} {x : Entry} : ∀ {n j m : Nat}, x ∈ run f n j m → ∃ i m', j ≤ i ∧ i < j + n ∧ x ∈ f i m' ∧ ∀ y ∈ f i m', y ∈ run f n j m
  | 0, _, _, h => by cases h
  | n + 1, j, m, h => by
    rcases List.mem_append.1 h with h | h
    · exact ⟨j, m, le_rfl, by omega, h, fun y hy => List.mem_append_left _ hy⟩
    · obtain ⟨i, m', h1, h2, h3, h4⟩ := run_part h
      exact ⟨i, m', by omega, by omega, h3, fun y hy => List.mem_append_right _ (h4 y hy)⟩

theorem zip8 {α β : Type} {xs : List α} {f : α × Nat → List β} {x : β} (h : x ∈ xs.zipIdx.flatMap f) : ∃ a i, i < xs.length ∧ x ∈ f (a, i) := by
  obtain ⟨⟨a, i⟩, h1, hx⟩ := List.mem_flatMap.1 h
  exact ⟨a, i, (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h1)).1, hx⟩

theorem scale_at {t j u m p0 p1 p2 p3 : Nat} {p : List (Nat × Nat)} {x : Entry} (h : x ∈ scale_ W w t j u m p0 p1 p2 p3 p) (hp : p.length = 8) (hx : isTc x.act = true) :
    (∃ i pc, i < 8 ∧ (x = ⟨t + 1, j, 50 * u + 5 + 2 * i, .tcld pc (256 + 128 * u + 16 * i) 16⟩ ∨ x = ⟨t + 1, j, 50 * u + 5 + 2 * i + 1, .tcst pc (256 + 128 * u + 16 * i) 16⟩)) ∧
      ∀ y ∈ [(⟨t + 1, j, 50 * u + 4, .fence .tcAfter⟩ : Entry), ⟨t + 1, j, 50 * u + 25, .tcwait p2 true⟩, ⟨t + 1, j, 50 * u + 26, .tcwait p3 false⟩], y ∈ scale_ W w t j u m p0 p1 p2 p3 p := by
  unfold scale_ at h ⊢
  dsimp only at h ⊢
  by_cases hot : W.hot w (m + 1) = true
  · rw [ite_eq_left hot] at h ⊢
    constructor
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> cases hx
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · cases hx
            · unfold again at h
              obtain ⟨⟨a, b⟩, i, hi, h⟩ := zip8 h
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl
              · exact ⟨i, a, by omega, .inl rfl⟩
              · exact ⟨i, b, by omega, .inr rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> cases hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> cases hx
    · intro y hy
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact List.mem_append_left _ (.head _)
      · exact List.mem_append_right _ (.head _)
      · exact List.mem_append_right _ (.tail _ (.head _))
  · rw [ite_eq_right hot] at h
    exfalso
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hx

theorem out_at {t n u p0 p1 : Nat} {p : List Nat} {x : Entry} (h : x ∈ layOut w t n u p0 p1 p) (hp : p.length = 8) (hx : isTc x.act = true) : ∃ i pc, i < 8 ∧ x = ⟨t + 1, n, 50 * u + 7 + 3 * i, .tcld pc (256 + 128 * u + 16 * i) 16⟩ := by
  unfold layOut at h; dsimp only at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hx
    · obtain ⟨a, i, hi, h⟩ := zip8 h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨i, a, by omega, rfl⟩
      · cases hx
      · cases hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> cases hx

theorem tc8 (hw : 8 ≤ w ∧ w < 12) {x : Entry} (h : x ∈ prog k q c W w l) (hx : isTc x.act = true) : TcU k q c W w l x := by
  have h0 := h
  unfold prog at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exfalso
      have : Each (fun x => isTc x.act = false) (before W w l) := by
        unfold before start start8
        rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left hw.2]
        each
        all_goals rfl
      rw [this.all x h] at hx; cases hx
    · obtain ⟨t, m, -, ht, h, hall⟩ := run_part h
      have hall : ∀ y ∈ step k q c W w l t m, y ∈ prog k q c W w l := fun y hy => List.mem_append_left _ (List.mem_append_right _ (hall y hy))
      unfold step at h hall
      rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left hw.2] at h hall
      unfold step8 at h hall
      dsimp only at h hall
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_append.1 h with h | h
            · rcases List.mem_append.1 h with h | h
              · obtain ⟨j, m', -, hj, h, hall'⟩ := run_part h
                have hall : ∀ y ∈ part8 W w t j m', y ∈ prog k q c W w l := fun y hy => hall y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hall' y hy))))))
                unfold part8 at h hall
                by_cases h0 : j = 0
                · rw [ite_eq_left h0] at h
                  exfalso
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl | rfl | rfl | rfl <;> cases hx
                · rw [ite_eq_right h0] at h hall
                  dsimp only at h hall
                  rcases List.mem_append.1 h with h | h
                  · obtain ⟨⟨i, pc, hi, rfl | rfl⟩, h2⟩ := scale_at h rfl hx
                    · exact .ald (u := 0) hw (by omega) (by omega) (by omega) (by omega) hi ⟨hall _ (List.mem_append_left _ (h2 _ (.head _))), hall _ (List.mem_append_left _ (h2 _ (.tail _ (.head _)))), hall _ (List.mem_append_left _ (h2 _ (.tail _ (.tail _ (.head _)))))⟩
                    · exact .ast (u := 0) hw (by omega) (by omega) (by omega) (by omega) hi ⟨hall _ (List.mem_append_left _ (h2 _ (.head _))), hall _ (List.mem_append_left _ (h2 _ (.tail _ (.head _)))), hall _ (List.mem_append_left _ (h2 _ (.tail _ (.tail _ (.head _)))))⟩
                  · obtain ⟨⟨i, pc, hi, rfl | rfl⟩, h2⟩ := scale_at h rfl hx
                    · exact .ald (u := 1) hw (by omega) (by omega) (by omega) (by omega) hi ⟨hall _ (List.mem_append_right _ (h2 _ (.head _))), hall _ (List.mem_append_right _ (h2 _ (.tail _ (.head _)))), hall _ (List.mem_append_right _ (h2 _ (.tail _ (.tail _ (.head _)))))⟩
                    · exact .ast (u := 1) hw (by omega) (by omega) (by omega) (by omega) hi ⟨hall _ (List.mem_append_right _ (h2 _ (.head _))), hall _ (List.mem_append_right _ (h2 _ (.tail _ (.head _)))), hall _ (List.mem_append_right _ (h2 _ (.tail _ (.tail _ (.head _)))))⟩
              · obtain ⟨i, pc, hi, rfl⟩ := out_at h rfl hx
                exact .out (u := 0) hw (by omega) (by omega) hi
            · obtain ⟨i, pc, hi, rfl⟩ := out_at h rfl hx
              exact .out (u := 1) hw (by omega) (by omega) hi
          · exfalso
            obtain ⟨-, h⟩ := mem_only.1 h; obtain rfl := List.mem_singleton.1 h; cases hx
        · exfalso
          obtain ⟨-, h⟩ := mem_only.1 h; obtain rfl := List.mem_singleton.1 h; cases hx
      · exfalso
        unfold answer at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> cases hx
  · exfalso
    unfold fin at h
    rw [ite_eq_right (show ¬w < 8 by omega), ite_eq_left hw.2] at h
    unfold fin8 at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> cases hx

/-! ## The other warps -/

theorem ent_eq {t j s s' : Nat} {a a' : Act} (h2 : s = s') (h3 : a = a') : (⟨t, j, s, a⟩ : Entry) = ⟨t, j, s', a'⟩ := by rw [h2, h3]

set_option maxHeartbeats 4000000 in
theorem tc_else (hw : w < 16) (h8 : ¬(8 ≤ w ∧ w < 12)) : Each (TcAll k q c W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals exact .none rfl
  · intro h; unfold start0; each
    all_goals exact .none rfl
  · intro h h'; exact (h8 ⟨h, h'⟩).elim
  · intro h; unfold start12; each
    all_goals exact .none rfl
  · intro t ht m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals first
        | exact .none rfl
        | (refine .of (.ld (i := 0) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.ld (i := 1) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.ld (i := 2) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.ld (i := 3) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.st (i := 0) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.st (i := 1) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.st (i := 2) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
        | (refine .of (.st (i := 3) h1 ht ?_ (by omega)) (ent_eq (by ar) rfl); omega)
    · exact (h8 ⟨Nat.le_of_not_lt h1, h2⟩).elim
    · have n1 := n_pos (k := k) (q := q) (c := c) (W := W) t
      unfold step12 part12 weigh eight six done_ answer; each
      all_goals first | exact .none rfl | skip
      all_goals dsimp only
      all_goals try (have h0 := ‹_ = 0›; subst h0)
      all_goals first
        | (refine .of (.scores h3 ‹_› ht ?_ ?_ ?_) (ent_eq ?_ rfl) <;> first | omega | (unfold sAt; split_ifs <;> omega))
        | (refine .of (.sums h3 ‹_› ht ?_ ?_ ?_ ?_) (ent_eq ?_ rfl) <;> first | omega | (unfold mAt; split_ifs <;> omega))
    · unfold step13 answer; each
      all_goals exact .none rfl
    · unfold step14 part14 bring bringQ answer; each
      all_goals exact .none rfl
    · unfold step15 answer; each
      all_goals exact .none rfl
  · unfold fin; split_ifs
    · unfold fin0; each
      all_goals exact .none rfl
    · unfold fin8; each
      all_goals exact .none rfl
    · unfold fin12; each
      all_goals exact .none rfl
    · unfold fin14; each
      all_goals exact .none rfl
    · exact .nil
end Lachesis.FA4Causal
