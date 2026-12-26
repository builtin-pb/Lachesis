import Kernels.FA4Causal.Paths

/-! # Which entry touches which place, when -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l : Nat}

section
variable (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat)
local notation "n_" => W.n k q c
local notation "K_" => W.K k q c

/-- The data accesses of a trace, by place. -/
inductive Data_ : Place → Act → Prop
  | scale {t j} (hw : w < 8) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) : Data_ (t + 1, j, if j < n_ t then 7 else 0) (.st fun l => scaleAt (w / 4) (rowOf w l))
  | top {t} (hw : w < 8) (ht : t < W.T) : Data_ (t + 1, n_ t, 1) (.st fun l => maxAt (w / 4) (rowOf w l))
  | ldScale {t j u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (hu : u < 2) : Data_ (t + 1, j, 50 * u + 1) (.ld fun l => scaleAt u (rowOf w l))
  | ldTop {t u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) : Data_ (t + 1, n_ t, 50 * u + 2) (.ld fun l => maxAt u (rowOf w l))
  | piece {t u i} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) (hi : i < 16) : Data_ (t + 1, n_ t, 50 * u + 8 + 3 * (i / 2) + i % 2) (.stv fun l => pieceAt u (rowOf w l) i)
  | lse {t u} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hu : u < 2) (hr : q.row0 (W.block k c t) + rowOf w l + 128 * u < q.queries) : Data_ (t + 1, n_ t, 100 + u) (.stl (q.tileH (W.block k c t)) (q.tileB (W.block k c t)) (q.row0 (W.block k c t) + rowOf w l + 128 * u))
  | loadQ {t u v} (hw : w = 14) (hl : l = W.lead w) (ht : t < W.T) (hu : u < 2) (hv : v < 2) : Data_ (t + 1, 0, 15 + 10 * u + 2 * v) (.load (qAt u + 16384 * v) (qFull u) .q (64 * v) (q.row0 (W.block k c t) + 128 * u) (q.tileH (W.block k c t)) (q.tileB (W.block k c t)))
  | loadK {t j a v} (hw : w = 14) (hl : l = W.lead w) (ht : t < W.T) (hj : j < n_ t) (ha : a < 2) (hv : v < 2) : Data_ (t + 1, j, 30 * a + 5 + 2 * v) (.load (kAt ((2 * (K_ t + j) + a) % 3) + 16384 * v) (kFull ((2 * (K_ t + j) + a) % 3)) (if a = 0 then .k else .v) (64 * v) (q.key0 (W.block k c t) j) (q.tileH (W.block k c t)) (q.tileB (W.block k c t)))
  | store {t u v} (hw : w = 13) (ht : t < W.T) (hu : u < 2) (hv : v < 2) : Data_ (t + 1, 0, 4 * u + 1 + v) (.store (outAt_ u + 16384 * v) (64 * v) (q.row0 (W.block k c t) + 128 * u) (q.tileH (W.block k c t)) (q.tileB (W.block k c t)))
  | commitG {t u} (hw : w = 13) (ht : t < W.T) (hu : u < 2) : Data_ (t + 1, 0, 4 * u + 3) .commitG
  | waitRead {t v} (hw : w = 13) (ht : t < W.T) (hv : v < 2) : Data_ (t + 1, 0, 11 - 3 * v) (.waitRead v)
  | scores {t j u i} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (hj : j < n_ t) (hu : u < 2) (hi : i < 8) : Data_ (t + 1, j, (if j = 0 then 10 + 20 * u else 24 + 31 * u) + i) (.scores u (2 * (K_ t + j) % 3) i)
  | sums {t j u i acc} (hw : w = 12) (hl : l = W.lead w) (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ n_ t) (hu : u < 2) (hi : i < 8) : Data_ (t + 1, j, (if j < n_ t then 8 + 32 * u else 12 + 20 * u) + (if i < 6 then i else i + 2)) (.sums u ((2 * (K_ t + j) - 1) % 3) i acc)
end

/-- Whether the table speaks of an action. -/
def isData : Act → Bool | .st _ | .ld _ | .stv _ | .stl _ _ _ | .load .. | .store .. | .commitG | .waitRead _ | .scores .. | .sums .. => true | _ => false
structure DataAll (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (x : Entry) : Prop where
  all : isData x.act = true → Data_ k q c W w l x.place x.act
theorem DataAll.none {x : Entry} (h : isData x.act = false) : DataAll k q c W w l x := ⟨fun h' => by rw [h] at h'; cases h'⟩
theorem DataAll.of {x : Entry} {pl : Place} {a : Act} (h : Data_ k q c W w l pl a) (e : pl = x.place) (ha : a = x.act) : DataAll k q c W w l x := ⟨fun _ => ha ▸ e ▸ h⟩
macro "dt" t:term : tactic => `(tactic| exact .of $t (pl_eq (by ar) (by ar)) (by first | rfl | (congr 1 <;> first | rfl | omega)))

set_option maxHeartbeats 4000000 in
theorem data_all (hw : w < 16) : Each (DataAll k q c W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals exact .none rfl
  · intro h; unfold start0; each
    all_goals exact .none rfl
  · intro h h'; unfold start8; each
    all_goals exact .none rfl
  · intro h; unfold start12; each
    all_goals exact .none rfl
  · intro t ht m
    have n1 := n_pos (k := k) (q := q) (c := c) (W := W) t
    unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals first | exact .none rfl | skip
      all_goals first | (rename_i j _ hj _ h0; dt (.scale (j := j) h1 ht (by omega) (by omega))) | (rename_i j _ hj _ h0 _; dt (.scale (j := j) h1 ht (by omega) (by omega))) | dt (.scale (j := W.n k q c t) h1 ht n1 le_rfl) | dt (.top h1 ht)
    · have h8 : 8 ≤ w ∧ w < 12 := ⟨Nat.le_of_not_lt h1, h2⟩
      unfold step8 part8 scale_ again layOut answer; each
      all_goals first | exact .none rfl | skip
      all_goals first
        | (rename_i j _ hj _ h0; first | dt (.ldScale (j := j) (u := 0) h8 ht (by omega) (by omega) (by omega)) | dt (.ldScale (j := j) (u := 1) h8 ht (by omega) (by omega) (by omega)))
        | dt (.ldScale (j := W.n k q c t) (u := 0) h8 ht n1 le_rfl (by omega)) | dt (.ldScale (j := W.n k q c t) (u := 1) h8 ht n1 le_rfl (by omega)) | dt (.ldTop (u := 0) h8 ht (by omega)) | dt (.ldTop (u := 1) h8 ht (by omega))
        | (rename_i hr; first | exact .of (.lse (u := 0) h8 ht (by omega) hr) rfl rfl | exact .of (.lse (u := 1) h8 ht (by omega) hr) rfl rfl)
        | skip
      all_goals first | dt (.piece (u := 0) (i := 0) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 1) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 2) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 3) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 4) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 5) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 6) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 7) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 8) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 9) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 10) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 11) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 12) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 13) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 14) h8 ht (by omega) (by omega)) | dt (.piece (u := 0) (i := 15) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 0) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 1) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 2) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 3) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 4) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 5) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 6) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 7) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 8) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 9) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 10) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 11) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 12) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 13) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 14) h8 ht (by omega) (by omega)) | dt (.piece (u := 1) (i := 15) h8 ht (by omega) (by omega))
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals first | exact .none rfl | skip
      all_goals dsimp only
      all_goals first | (rename_i j _ hj _ h0 hl; first | dt (.scores (j := j) (u := 0) (i := 0) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 1) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 2) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 3) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 4) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 5) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 6) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 0) (i := 7) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 0) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 1) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 2) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 3) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 4) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 5) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 6) h3 hl ht (by omega) (by omega) (by omega)) | dt (.scores (j := j) (u := 1) (i := 7) h3 hl ht (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 0) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 1) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 2) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 3) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 4) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 5) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 6) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 0) (i := 7) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 0) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 1) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 2) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 3) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 4) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 5) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 6) h3 hl ht (by omega) (by omega) (by omega) (by omega)) | dt (.sums (j := j) (u := 1) (i := 7) h3 hl ht (by omega) (by omega) (by omega) (by omega))) | (rename_i hl; first | dt (.sums (j := W.n k q c t) (u := 0) (i := 0) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 1) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 2) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 3) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 4) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 5) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 6) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 0) (i := 7) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 0) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 1) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 2) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 3) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 4) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 5) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 6) h3 hl ht n1 le_rfl (by omega) (by omega)) | dt (.sums (j := W.n k q c t) (u := 1) (i := 7) h3 hl ht n1 le_rfl (by omega) (by omega)))
    · unfold step13 answer; each
      all_goals first | exact .none rfl | dt (.store (u := 0) (v := 0) h4 ht (by omega) (by omega)) | dt (.store (u := 0) (v := 1) h4 ht (by omega) (by omega)) | dt (.store (u := 1) (v := 0) h4 ht (by omega) (by omega)) | dt (.store (u := 1) (v := 1) h4 ht (by omega) (by omega)) | dt (.commitG (u := 0) h4 ht (by omega)) | dt (.commitG (u := 1) h4 ht (by omega)) | dt (.waitRead (v := 0) h4 ht (by omega)) | dt (.waitRead (v := 1) h4 ht (by omega))
    · unfold step14 part14 bring bringQ answer; each
      all_goals first | exact .none rfl | skip
      all_goals (rename_i j _ hj _ h0 hl; try subst h0)
      all_goals first
        | dt (.loadK (j := j) (a := 0) (v := 0) h5 hl ht (by omega) (by omega) (by omega)) | dt (.loadK (j := j) (a := 0) (v := 1) h5 hl ht (by omega) (by omega) (by omega)) | dt (.loadK (j := j) (a := 1) (v := 0) h5 hl ht (by omega) (by omega) (by omega)) | dt (.loadK (j := j) (a := 1) (v := 1) h5 hl ht (by omega) (by omega) (by omega))
        | dt (.loadQ (u := 0) (v := 0) h5 hl ht (by omega) (by omega)) | dt (.loadQ (u := 0) (v := 1) h5 hl ht (by omega) (by omega)) | dt (.loadQ (u := 1) (v := 0) h5 hl ht (by omega) (by omega)) | dt (.loadQ (u := 1) (v := 1) h5 hl ht (by omega) (by omega)) | dt (.loadK (j := 0) (a := 0) (v := 0) h5 hl ht (by omega) (by omega) (by omega)) | dt (.loadK (j := 0) (a := 0) (v := 1) h5 hl ht (by omega) (by omega) (by omega)) | dt (.loadK (j := 0) (a := 1) (v := 0) h5 hl ht (by omega) (by omega) (by omega)) | dt (.loadK (j := 0) (a := 1) (v := 1) h5 hl ht (by omega) (by omega) (by omega))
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
