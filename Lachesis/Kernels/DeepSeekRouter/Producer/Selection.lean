import Kernels.DeepSeekRouter.Producer.Keys
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise

/-!
# Routing by repeated warp maximum

Each lane has either one key or the four keys sorted by the compare-exchange network.
The next pair of reductions sees the head keys. A winning lane shifts
out its head, appending the reset key. When the real scores outrank the
reset score, this removes exactly the greatest remaining key.

The set of remaining keys counts distinct keys. The proof needs no
assumption that a particular lane wins, or that all winners come from
different lanes.
-/

namespace Lachesis.Router.Producer.Key

/-- The four registers r292, r296, r295, r293 after the five compare-and-swap pairs. -/
def order4 (a b c d : Nat) : List Nat :=
  let ac := AluOp.apply (.min 64 false) [a,c]
  let AC := AluOp.apply (.max 64 false) [a,c]
  let bd := AluOp.apply (.min 64 false) [b,d]
  let BD := AluOp.apply (.max 64 false) [b,d]
  let u := AluOp.apply (.min 64 false) [AC,BD]
  let v := AluOp.apply (.max 64 false) [ac,bd]
  [AluOp.apply (.max 64 false) [AC,BD], AluOp.apply (.max 64 false) [u,v],
   AluOp.apply (.min 64 false) [u,v], AluOp.apply (.min 64 false) [ac,bd]]

private theorem swap_pair (x y : Nat) (xs : List Nat) :
    (max x y :: min x y :: xs).Perm (x :: y :: xs) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact .swap _ _ _
  · rw [max_eq_left h,min_eq_right h]

private theorem compare4 (a b c d : Nat) :
    let ac := min a c
    let AC := max a c
    let bd := min b d
    let BD := max b d
    let u := min AC BD
    let v := max ac bd
    let out := [max AC BD,max u v,min u v,min ac bd]
    out.Perm [a,b,c,d] ∧ out.Pairwise (· ≥ ·) := by
  intro ac AC bd BD u v out
  constructor
  · have p : out.Perm [max AC BD,u,v,min ac bd] := (swap_pair u v _).cons _
    have q : [max AC BD,u,v,min ac bd].Perm [AC,BD,ac,bd] :=
      (swap_pair AC BD _).trans (((swap_pair ac bd []).cons BD).cons AC)
    have r : [AC,ac,BD,bd].Perm [a,c,b,d] :=
      (swap_pair a c _).trans (((swap_pair b d []).cons c).cons a)
    exact p.trans <| q.trans <| ((List.Perm.swap ac BD [bd]).cons AC).trans <|
      r.trans ((List.Perm.swap b c [d]).cons a)
  · have h₀ : ac ≤ AC := (min_le_left a c).trans (le_max_left _ _)
    have h₁ : bd ≤ BD := (min_le_left b d).trans (le_max_left _ _)
    have hv : v ≤ max AC BD := max_le_max h₀ h₁
    have hu : min ac bd ≤ u := min_le_min h₀ h₁
    refine List.Pairwise.cons_cons_of_trans ?_ (List.Pairwise.cons_cons_of_trans ?_
      (List.pairwise_pair.mpr ?_))
    · exact max_le (min_le_max ..) hv
    · exact min_le_max ..
    · exact le_min hu (min_le_max ..)

theorem order4_spec {a b c d : Nat} (ha : a < 2^64) (hb : b < 2^64) (hc : c < 2^64) (hd : d < 2^64) :
    (∀ x, x ∈ order4 a b c d ↔ x ∈ [a,b,c,d]) ∧
    ([a,b,c,d].Nodup → (order4 a b c d).Pairwise (· > ·)) := by
  have mac : min a c < 2^64 := min_lt_of_left_lt ha
  have mbd : min b d < 2^64 := min_lt_of_left_lt hb
  have u : min (max a c) (max b d) < 2^64 := min_lt_of_left_lt (max_lt ha hc)
  have v := max_lt mac mbd
  simp only [order4, min_eq ha hc, min_eq hb hd, max_eq ha hc, max_eq hb hd,
    min_eq (max_lt ha hc) (max_lt hb hd), max_eq (max_lt ha hc) (max_lt hb hd),
    min_eq mac mbd, max_eq mac mbd, min_eq u v, max_eq u v]
  obtain ⟨hp,ho⟩ := compare4 a b c d
  refine ⟨fun _ => hp.mem_iff,fun hn => ?_⟩
  exact ho.imp₂ (S := (· ≠ ·)) (fun _ _ h e => lt_of_le_of_ne h e.symm) (hp.nodup_iff.mpr hn)

/-- The packed result of the high and low reductions. -/
def winner (r : Offers × Offers) : Nat :=
  pack (reduxOf (.max 32 false) 0 r.1) (reduxOf (.max 32 false) 0 r.2)

/-- Next lane registers after comparing the packed maximum with the head. -/
def shift (m pad : Nat) (xs : List Nat) : List Nat :=
  if AluOp.apply (.setp .eq 64 false) [m,xs.headD 0] = 0 then xs else xs.tail ++ [pad]

theorem shift_one (m pad a : Nat) :
    shift m pad [a] = [AluOp.apply .selp [pad,a,AluOp.apply (.setp .eq 64 false) [m,a]]] := by
  simp only [shift, List.headD_cons, List.tail_cons, List.nil_append, AluOp.apply]
  split <;> simp_all

theorem shift_four (m pad a b c d : Nat) :
    let p := AluOp.apply (.setp .eq 64 false) [m,a]
    shift m pad [a,b,c,d] = [AluOp.apply .selp [b,a,p],AluOp.apply .selp [c,b,p],
      AluOp.apply .selp [d,c,p],AluOp.apply .selp [pad,d,p]] := by
  simp only [shift, List.headD_cons, List.tail_cons, List.cons_append, List.nil_append, AluOp.apply]
  split <;> simp_all

theorem shift_eq {m pad a : Nat} {xs : List Nat} (hm : m < 2^64) (ha : a < 2^64) :
    shift m pad (a::xs) = if m = a then xs ++ [pad] else a::xs := by
  simp only [shift, List.headD_cons, List.tail_cons, AluOp.apply, Cmp.on, Cmp.test,
    Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ha, beq_iff_eq, Int.ofNat_inj]
  split <;> simp_all

/-- At each pair of warp instances the offered operands come from the current lane heads.
The first instance sees the original keys. -/
def Rounds (pad : Fin 32 → Nat) : (Fin 32 → List Nat) → List (Offers × Offers) → Prop
  | _, [] => True
  | xs, r :: rs => (∀ q, Offered r.1 r.2 q ((xs q).headD 0)) ∧
      Rounds pad (fun q => shift (winner r) (pad q) (xs q)) rs

/-- An ordered selection from the candidates in `s`, greatest first.
Each selected key outranks every candidate left out. -/
structure Top (s : Finset Nat) (v : Nat → Nat) (ys : List Nat) : Prop where
  mem : ∀ x ∈ ys, x ∈ s
  descending : ys.Pairwise fun x y => v y < v x
  dominates : ∀ x ∈ ys, ∀ y ∈ s, y ∉ ys → v y < v x

theorem Top.nodup {s : Finset Nat} {v : Nat → Nat} {ys : List Nat} (h : Top s v ys) : ys.Nodup :=
  h.descending.imp (S := (· ≠ ·)) (fun {_ _} h e => (ne_of_lt h) (congrArg v e.symm))

/-- A key with a high word above the reset score. -/
def Live (x : Nat) : Prop := 8388607 < x / 2^32

theorem reset_dead (l : Nat) : ¬ Live (reset l) := by
  rw [Live, reset_eq]
  omega

theorem reset_lt (l : Nat) : reset l < 2^64 := by
  rw [reset_eq]
  omega

/-- Every live key ranks strictly behind its predecessors.
Trailing reset keys can repeat. -/
structure Queue (xs : List Nat) : Prop where
  ne : xs ≠ []
  fit : ∀ x ∈ xs, x < 2^64
  ordered : xs.Pairwise fun x y => Live y → y < x

variable {x m pad : Nat} {xs : List Nat}

theorem Queue.head (h : Queue xs) : xs.headD 0 ∈ xs := by
  cases xs with
  | nil => exact (h.ne rfl).elim
  | cons => exact .head _

theorem Queue.upper (h : Queue xs) (hx : x ∈ xs) (hv : Live x) : x ≤ xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rcases List.mem_cons.mp hx with rfl|hm
    · exact le_rfl
    · exact ((List.pairwise_cons.mp h.ordered).1 x hm hv).le

theorem Queue.next (h : Queue xs) (hp : pad < 2^64) (hd : ¬ Live pad) (hm : m < 2^64) :
    Queue (shift m pad xs) := by
  cases xs with
  | nil => exact (h.ne rfl).elim
  | cons a xs =>
    rw [shift_eq hm (h.fit a (.head _))]
    split
    · refine ⟨by simp,?_,List.pairwise_append.mpr ⟨(List.pairwise_cons.mp h.ordered).2,by simp,?_⟩⟩
      · intro x hx
        rcases List.mem_append.mp hx with hy|hy
        · exact h.fit x (.tail _ hy)
        · rwa [List.mem_singleton.mp hy]
      · intro _ _ x hx
        rw [List.mem_singleton.mp hx]
        exact fun h => (hd h).elim
    · exact h

theorem Queue.survives (h : Queue xs) (hd : ¬ Live pad) (hm : m < 2^64)
    (hle : xs.headD 0 ≤ m) (hx : Live x) :
    x ∈ shift m pad xs ↔ x ≠ m ∧ x ∈ xs := by
  cases xs with
  | nil => exact (h.ne rfl).elim
  | cons a xs =>
    have ht := (List.pairwise_cons.mp h.ordered).1
    rw [shift_eq hm (h.fit a (.head _))]
    split
    · subst m
      have hne : x ≠ pad := fun e => hd (e ▸ hx)
      simp only [List.mem_append, hne, List.not_mem_nil, or_false, List.mem_cons]
      exact ⟨fun z => ⟨(ht _ z hx).ne, .inr z⟩,fun ⟨hn,z⟩ => z.resolve_left hn⟩
    · have hu := h.upper (x := x)
      simp only [List.headD_cons] at hle hu
      exact ⟨fun z => ⟨by have := hu z hx; omega,z⟩,fun z => z.2⟩

/-- As long as enough distinct keys outrank negative infinity, the high/low pairs
select exactly the top keys, even if several of them start in the same lane. -/
theorem Rounds.top {pads : Fin 32 → Nat} {lanes : Fin 32 → List Nat}
    {rs : List (Offers × Offers)} {s : Finset Nat} (hr : Rounds pads lanes rs)
    (hp : ∀ q, pads q < 2^64 ∧ ¬ Live (pads q)) (hq : ∀ q, Queue (lanes q))
    (hs : ∀ x, x ∈ s ↔ Live x ∧ ∃ q, x ∈ lanes q)
    (hn : rs.length ≤ s.card) : Top s id (rs.map winner) := by
  induction rs generalizing lanes s with
  | nil => exact ⟨by simp,by simp,by simp⟩
  | cons r rs ih =>
    let m := winner r
    let next := fun q => shift m (pads q) (lanes q)
    obtain ⟨ho,hr'⟩ := hr
    have hselect : (∃ q, m = (lanes q).headD 0) ∧ ∀ q x, Offered r.1 r.2 q x → x ≤ m :=
      selected_pack (P := fun q x => x = (lanes q).headD 0)
        (fun q _ e => (e.symm ▸ (hq q).fit _ (hq q).head)) (fun q => ⟨_,rfl,ho q⟩)
    obtain ⟨j,hj⟩ := hselect.1
    have hle (q) : (lanes q).headD 0 ≤ m := hselect.2 _ _ (ho q)
    have hm : m < 2^64 := hj.symm ▸ (hq j).fit _ (hq j).head
    have hm' : m ∈ lanes j := hj.symm ▸ (hq j).head
    have hmax (x) (hx : x ∈ s) : x ≤ m := by
      obtain ⟨hv,q,h⟩ := (hs x).mp hx
      exact ((hq q).upper h hv).trans (hle q)
    have hmS : m ∈ s := by
      refine (hs m).mpr ⟨?_,j,hm'⟩
      obtain ⟨x,h⟩ := Finset.card_pos.mp (show 0 < s.card by simp only [List.length_cons] at hn; omega)
      have hv := ((hs x).mp h).1
      exact lt_of_lt_of_le hv (Nat.div_le_div_right (hmax _ h))
    have hrest (x) : x ∈ s.erase m ↔ Live x ∧ ∃ q, x ∈ next q := by
      simp only [Finset.mem_erase, hs]
      constructor
      · rintro ⟨hx,hv,q,h⟩
        exact ⟨hv,q,((hq q).survives (hp q).2 hm (hle q) hv).mpr ⟨hx,h⟩⟩
      · rintro ⟨hv,q,h⟩
        obtain ⟨hx,hm⟩ := ((hq q).survives (hp q).2 hm (hle q) hv).mp h
        exact ⟨hx,hv,q,hm⟩
    have hn' : rs.length ≤ (s.erase m).card := by
      rw [Finset.card_erase_of_mem hmS]
      simp only [List.length_cons] at hn
      omega
    have h := ih hr' (fun q => (hq q).next (hp q).1 (hp q).2 hm) hrest hn'
    change Top s id (m :: rs.map winner)
    refine ⟨List.forall_mem_cons.mpr ⟨hmS, fun x hx => (Finset.mem_erase.mp (h.mem x hx)).2⟩,
      List.pairwise_cons.mpr ⟨?_,h.descending⟩,?_⟩
    · intro x hx
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp (h.mem x hx)
      exact lt_of_le_of_ne (hmax x hmem) hne
    · intro x hx y hy hn
      have hne : y ≠ m := fun e => hn (List.mem_cons.mpr (.inl e))
      rcases List.mem_cons.mp hx with rfl|hx
      · exact lt_of_le_of_ne (hmax y hy) hne
      · exact h.dominates x hx y (Finset.mem_erase.mpr ⟨hne,hy⟩) (fun g => hn (.tail _ g))

/-- The complement and mask used for both inserting and extracting indices. -/
def index (x : Nat) := AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535]

def encode (bits i : Nat) := pack (score bits) (index i)

/-- Indices emitted by a sequence of paired warp reductions. -/
def indices (rs : List (Offers × Offers)) : List Nat := (rs.map winner).map index

theorem index_pack (h l : Nat) : index (pack h l) = index l := by
  have e : pack h l % 2^32 = l % 2^32 := by rw [pack_eq]; omega
  simp only [index, AluOp.apply, e]

theorem index_winner (r : Offers × Offers) :
    index (winner r) = AluOp.apply (.and 32) [AluOp.apply (.not 32)
      [reduxOf (.max 32 false) 0 r.2],65535] := index_pack _ _

theorem index_xor {i : Nat} (h : i ≤ 65535) :
    AluOp.apply (.xor 32) [AluOp.apply (.and 32) [i,65535],65535] = index i := by
  rw [and_index h, xor_index h, index, not_index h]

theorem index_encode {i : Nat} (v : Nat) (hi : i ≤ 65535) : index (encode v i) = i := by
  rw [encode, index_pack, index, index, not_index hi, not_index (by omega)]
  omega

theorem encode_lt (v i : Nat) : encode v i < 2^64 := by
  rw [encode, pack_eq]
  omega

theorem encode_high (v i : Nat) : encode v i / 2^32 = score v := by
  rw [encode, pack_eq]
  have := score_lt v
  omega

theorem encode_lt_iff {a b i j : Nat} (hi : i ≤ 65535) (hj : j ≤ 65535) :
    encode a i < encode b j ↔ score a < score b ∨ score a = score b ∧ j < i := by
  rw [encode,encode,pack_eq,pack_eq,index,index,not_index hi,not_index hj]
  have := score_lt a
  have := score_lt b
  omega

theorem encode_inj {a b i j : Nat} (hi : i ≤ 65535) (hj : j ≤ 65535)
    (h : encode a i = encode b j) : i = j := by
  simpa only [index_encode _ hi,index_encode _ hj] using congrArg index h

private theorem next_preserves {P : Nat → Prop} (m : Nat)
    (hp : P pad) (hn : xs ≠ []) (h : ∀ x ∈ xs, P x) :
    shift m pad xs ≠ [] ∧ ∀ x ∈ shift m pad xs, P x := by
  unfold shift
  split
  · exact ⟨hn,h⟩
  · refine ⟨by simp,fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hy|hy
    · exact h x (List.mem_of_mem_tail hy)
    · rwa [List.mem_singleton.mp hy]

/-- Lane-local range information is preserved without a score premise. -/
theorem Rounds.preserves {pads : Fin 32 → Nat} {lanes : Fin 32 → List Nat}
    {rs : List (Offers × Offers)} {P : Fin 32 → Nat → Prop} (hr : Rounds pads lanes rs)
    (hp : ∀ q, P q (pads q)) (hq : ∀ q, lanes q ≠ [] ∧ ∀ x ∈ lanes q, P q x) :
    ∀ r ∈ rs, ∀ q, ∃ x, P q x ∧ Offered r.1 r.2 q x := by
  induction rs generalizing lanes with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨ho,hr'⟩ := hr
    refine List.forall_mem_cons.mpr ⟨fun q => ⟨_,(hq q).2 _ ?_,ho q⟩,
      ih hr' (fun q => next_preserves _ (hp q) (hq q).1 (hq q).2)⟩
    cases he : lanes q with
    | nil => exact ((hq q).1 he).elim
    | cons => exact .head _

theorem indices_bound {rs : List (Offers × Offers)} {b : Nat}
    (h : ∀ r ∈ rs, 65535 - b ≤ reduxOf (.max 32 false) 0 r.2 ∧ reduxOf (.max 32 false) 0 r.2 ≤ 65535) :
    ∀ i ∈ indices rs, i ≤ b := by
  rw [indices,List.map_map]
  intro i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hl,hu⟩ := h r hr
  rw [Function.comp_apply,index_winner,not_index hu]
  omega

/-- Recover the original indices from a top list of packed keys. -/
theorem Top.indices {ys : List Nat} {s : Finset Nat} {f : Nat → Nat}
    (h : Top (s.image fun i => encode (f i) i) id ys) (hb : ∀ i ∈ s, i ≤ 65535) :
    Top s (fun i => encode (f i) i) (ys.map index) ∧
    (ys.map index).map (fun i => encode (f i) i) = ys := by
  have restore (y) (hy : y ∈ ys) : index y ∈ s ∧ encode (f (index y)) (index y) = y := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (h.mem _ hy)
    rw [index_encode _ (hb _ hi)]
    exact ⟨hi,rfl⟩
  refine ⟨⟨?_,List.pairwise_map.mpr ?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact (restore y hy).1
  · apply h.descending.imp_of_mem
    intro a b ha hb hab
    rwa [(restore _ ha).2,(restore _ hb).2]
  · intro i hi j hj hn
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    rw [(restore _ hy).2]
    refine h.dominates _ hy _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩) ?_
    exact fun g => hn (List.mem_map.mpr ⟨_,g,index_encode _ (hb _ hj)⟩)
  · rw [List.map_map]
    exact List.map_congr_left (l := ys) (g := id) (fun y hy => (restore y hy).2) |>.trans (List.map_id _)

#print axioms order4_spec
#print axioms Rounds.preserves
#print axioms Rounds.top
#print axioms Top.indices

end Lachesis.Router.Producer.Key
