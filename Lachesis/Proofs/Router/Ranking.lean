import Proofs.Router.Selection
import Proofs.Kit.Value.Round.Flush
import Mathlib.Data.Finset.Prod

/-!
# The router's three selections

The PTX orders finite binary32 scores numerically, with positive zero
ahead of negative zero. Equal score words favor the smaller ID.
Two winners in each warp supply the group sum. The first warp then
selects four groups and eight experts.

The score assumptions concern the actual words, including the rounded
group sums. The tanh result is within PTX's error, a bound these claims
do not use.
-/

namespace Lachesis.Router.Key

open Lachesis.Float

variable {x y : Nat}

/-- Inverse permutation of the score bits at PCs 162–167. -/
def unscore (s : Nat) : Nat :=
  AluOp.apply (.xor 32) [AluOp.apply .selp [4294967295,2147483648,
    AluOp.apply (.setp .gt 32 true) [s,4294967295]],s]

private theorem sign_test (hx : x < 2^32) :
    AluOp.apply (.setp .gt 32 true) [x,4294967295] = if x < 2^31 then 1 else 0 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, ↓reduceIte, decide_eq_true_eq,
    show toInt 32 4294967295 = -1 from rfl]
  unfold toInt
  split_ifs <;> omega

theorem score_eq (hx : x < 2^32) : score x = if x < 2^31 then 2^31+x else 2^32-1-x := by
  rw [score,sign_test hx]
  split
  next h =>
    change (2^31 ^^^ x) % 2^32 = _
    have hi : (2^31 ^^^ x) / 2^31 = 1 := by
      rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h,Nat.xor_zero,Nat.div_self (Nat.two_pow_pos _)]
    have lo : (2^31 ^^^ x) % 2^31 = x := by
      rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.zero_xor, Nat.mod_eq_of_lt h]
    omega
  · change ((2^32-1) ^^^ x) % 2^32 = _
    rw [Nat.xor_comm,xor_width hx]
    omega

theorem unscore_score (hx : x < 2^32) : unscore (score x) = x := by
  have undo (a : Nat) (ha : a < 2^32) : (a ^^^ ((a ^^^ x) % 2^32)) % 2^32 = x := by
    rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hx),← Nat.xor_assoc,Nat.xor_self,
      Nat.zero_xor,Nat.mod_eq_of_lt hx]
  rw [unscore,sign_test (score_lt x)]
  by_cases h : x < 2^31
  · have hh : ¬ score x < 2^31 := by rw [score_eq hx,ite_eq_left h]; omega
    rw [ite_eq_right hh,score,sign_test hx,ite_eq_left h]
    exact undo 2147483648 (by decide)
  · have hh : score x < 2^31 := by rw [score_eq hx,ite_eq_right h]; omega
    rw [ite_eq_left hh,score,sign_test hx,ite_eq_right h]
    exact undo 4294967295 (by decide)

theorem finite_live {i : Nat} (hx : x < 2^32) (hf : (f32.ex false x).fin = true) :
    Live (encode x i) := by
  have := f32_magnitude hf
  rw [Live,encode_high,score_eq hx]
  split <;> omega

/-- Expert IDs of whole groups. The quotient by 32 recovers the group. -/
def pool (gs : List Nat) : Finset Nat :=
  (gs.toFinset ×ˢ Finset.range 32).image fun p => 32*p.1 + p.2

theorem mem_pool {i : Nat} {gs : List Nat} : i ∈ pool gs ↔ i/32 ∈ gs := by
  simp only [pool,Finset.mem_image,Finset.mem_product,List.mem_toFinset,Finset.mem_range]
  constructor
  · rintro ⟨⟨g,q⟩,⟨hg,hq⟩,he⟩
    dsimp only at hq hg he
    rwa [show i/32 = g by omega]
  · exact fun hg => ⟨⟨i/32,i%32⟩,⟨hg,Nat.mod_lt _ (by decide)⟩,Nat.div_add_mod i 32⟩

theorem pool_card {gs : List Nat} (hg : gs.Nodup) : (pool gs).card = gs.length * 32 := by
  rw [pool,Finset.card_image_of_injOn,Finset.card_product,Finset.card_range,List.card_toFinset,
    List.dedup_eq_self.mpr hg]
  rintro ⟨a,b⟩ h ⟨c,d⟩ g e
  simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at h g
  dsimp only at e
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

variable {s t : Nat → Nat} {g : Nat} {gs : List Nat} {rs : List (Offers × Offers)}

/-- The score word of each real candidate is finite. -/
def FiniteScores (n : Nat) (s : Nat → Nat) : Prop :=
  ∀ i < n, s i < 2^32 ∧ (f32.ex false (s i)).fin = true

/-- First two maxima, PCs 128–153. -/
def PairRounds (s : Nat → Nat) (g : Nat) (rs : List (Offers × Offers)) : Prop :=
  rs.length = 2 ∧ Rounds (fun q => reset (index (32*g+q.val)))
    (fun q => [encode (s (32*g+q.val)) (32*g+q.val)]) rs

/-- Four group maxima, PCs 183–236. -/
def GroupRounds (t : Nat → Nat) (rs : List (Offers × Offers)) : Prop :=
  rs.length = 4 ∧ Rounds (fun q => reset (AluOp.apply (.xor 32) [q.val,65535]))
    (fun q => [pack (score (if q.val < 8 then t q.val else 4286578688))
      (AluOp.apply (.xor 32) [q.val,65535])]) rs

/-- One expert key for each of the four selected groups, PCs 238–325. -/
def candidate (s : Nat → Nat) (g : Nat) (q : Fin 32) : Nat :=
  encode (if g < 8 then s (32*g+q.val) else 4286578688) (32*g+q.val)

/-- Eight expert maxima, PCs 326–427. -/
def ExpertRounds (s : Nat → Nat) (gs : List Nat) (rs : List (Offers × Offers)) : Prop :=
  rs.length = 8 ∧ ∃ a b c d, gs = [a,b,c,d] ∧
    Rounds (fun q => reset (index (32*d+q.val)))
      (fun q => order4 (candidate s a q) (candidate s b q) (candidate s c q) (candidate s d q)) rs

theorem GroupRounds.bound (h : GroupRounds t rs) : ∀ i ∈ indices rs, i ≤ 8 := by
  apply indices_bound
  intro r hr
  refine group_range (h.2.preserves Group.reset (fun q => ⟨by simp,?_⟩) r hr)
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact Group.pack (fun hq => ite_eq_right (Nat.not_lt.mpr hq))

private theorem candidate_fit (s : Nat → Nat) (g : Nat) (q : Fin 32) :
    candidate s g q < 2^64 := encode_lt _ _

theorem reset_index (i : Nat) : reset (index i) = encode 0xff800000 i := by
  rw [reset_eq,encode,pack_eq,score_neg_inf]
  rfl

/-- All selected IDs belong to the shortlisted groups, including
replacement keys and repeats. -/
theorem ExpertRounds.mem (h : ExpertRounds s gs rs) (hg : ∀ i ∈ gs, i ≤ 8) :
    ∀ i ∈ indices rs, i/32 ∈ gs := by
  obtain ⟨_,a,b,c,d,rfl,h⟩ := h
  let p (_ : Fin 32) (x : Nat) := x < 2^64 ∧ index x / 32 ∈ [a,b,c,d]
  have member (q : Fin 32) (g : Nat) (h : g ∈ [a,b,c,d]) (v : Nat) :
      p q (encode v (32*g+q.val)) := by
    have := hg _ h
    refine ⟨encode_lt _ _,?_⟩
    rw [index_encode _ (by omega),show (32*g + q.val)/32 = g by omega]
    exact h
  have holds := h.preserves (P := p)
    (by intro q; rw [reset_index]; exact member q d (by simp) _)
    (by
      intro q
      refine ⟨by simp [order4],?_⟩
      intro x hx
      have fit (g : Nat) : candidate s g q < 2^64 := encode_lt _ _
      have hm := (order4_spec (fit a) (fit b) (fit c) (fit d)).1 x |>.mp hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> apply member <;> simp)
  intro i hi
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  obtain ⟨⟨q,hq⟩,_⟩ := selected_pack (P := p) (fun _ _ hx => hx.1) (holds r hr)
  exact hq.2

private theorem Rounds.ranked {pads : Fin 32 → Nat} {lanes : Fin 32 → List Nat}
    {domain : Finset Nat} (h : Rounds pads lanes rs)
    (hfit : ∀ i ∈ domain, i ≤ 65535)
    (hlive : ∀ i ∈ domain, Live (encode (s i) i)) (hn : rs.length ≤ domain.card)
    (hp : ∀ q, pads q < 2^64 ∧ ¬ Live (pads q)) (hq : ∀ q, Queue (lanes q))
    (hc : ∀ x, Live x → ((∃ q, x ∈ lanes q) ↔ ∃ i ∈ domain, encode (s i) i = x)) :
    Top domain (fun i => encode (s i) i) (indices rs) ∧
      (indices rs).map (fun i => encode (s i) i) = rs.map winner := by
  apply Top.indices _ hfit
  apply h.top hp hq
  · intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hlive i hi,(hc _ (hlive i hi)).mpr ⟨i,hi,rfl⟩⟩
    · exact fun ⟨hv,hm⟩ => (hc _ hv).mp hm
  · rw [Finset.card_image_of_injOn]
    · exact hn
    · intro i hi j hj he
      exact encode_inj (hfit i hi) (hfit j hj) he

private theorem Rounds.high {pads : Fin 32 → Nat} {lanes : Fin 32 → List Nat}
    (h : Rounds pads lanes rs) (hp : ∀ q, pads q < 2^64) (hq : ∀ q, Queue (lanes q)) :
    ∀ r ∈ rs, winner r / 2^32 = reduxOf (.max 32 false) 0 r.1 := by
  intro r hr
  have ho := h.preserves (P := fun _ x => x < 2^64) hp
    (fun q => ⟨(hq q).ne,(hq q).fit⟩) r hr
  obtain ⟨⟨_,x,hx,hi,lo⟩,_⟩ := selected (P := fun _ x => x < 2^64) (fun _ _ e => e) ho
  rw [winner,pack_eq,← hi,← lo]
  omega

/-- The winning high words decode to the two highest-scoring experts of the group. -/
theorem PairRounds.top (h : PairRounds s g rs) (hg : g < 8) (hf : FiniteScores 256 s) :
    Top (pool [g]) (fun i => encode (s i) i) (indices rs) ∧
    rs.map (fun r => unscore (reduxOf (.max 32 false) 0 r.1)) = (indices rs).map s := by
  have small (i) (hi : i ∈ pool [g]) : i < 256 := by
    rw [mem_pool,List.mem_singleton] at hi
    omega
  have hq (q : Fin 32) : Queue [encode (s (32*g+q.val)) (32*g+q.val)] :=
    ⟨by simp,List.forall_mem_singleton.mpr (encode_lt _ _),by simp⟩
  have hn : rs.length ≤ (pool [g]).card := by
    rw [h.1,pool_card (by simp)]
    simp
  have ho := h.2.ranked (s := s) (domain := pool [g])
    (fun i hi => (small i hi).le.trans (by decide))
    (fun i hi => finite_live (hf i (small i hi)).1 (hf i (small i hi)).2) hn
    (fun _ => ⟨reset_lt _,reset_dead _⟩) hq
  obtain ⟨ht,he⟩ := ho (by
    intro x _
    simp only [List.mem_singleton,mem_pool]
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨_,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨i%32,by omega⟩,?_⟩
      dsimp only
      rw [show 32*g+i%32 = i by omega])
  refine ⟨ht,?_⟩
  have hr : rs.map (fun r => unscore (reduxOf (.max 32 false) 0 r.1)) =
      (rs.map winner).map (fun x => unscore (x/2^32)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [Function.comp_apply,h.2.high (fun _ => reset_lt _) hq r hr]
  rw [hr,← he,List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply,encode_high,unscore_score (hf i (small _ (ht.mem i hi))).1]

theorem GroupRounds.top (h : GroupRounds t rs) (hf : FiniteScores 8 t) :
    Top (Finset.range 8) (fun i => encode (t i) i) (indices rs) := by
  have h' := h.2
  have hw (q : Fin 32) : AluOp.apply (.xor 32) [q.val,65535] = index q.val := by
    rw [xor_index (by omega),index,not_index (by omega)]
  simp only [hw] at h'
  refine (h'.ranked (s := t) (domain := Finset.range 8)
    (fun i hi => (Finset.mem_range.mp hi).le.trans (by decide))
    (fun i hi => finite_live (hf i (Finset.mem_range.mp hi)).1 (hf i (Finset.mem_range.mp hi)).2)
    (by rw [h.1,Finset.card_range]; decide) (fun _ => ⟨reset_lt _,reset_dead _⟩) ?_ ?_).1
  · exact fun _ => ⟨by simp, List.forall_mem_singleton.mpr (encode_lt _ _),by simp⟩
  intro x hx
  simp only [List.mem_singleton,Finset.mem_range]
  constructor
  · rintro ⟨q,rfl⟩
    by_cases hq : q.val < 8
    · rw [ite_eq_left hq]
      exact ⟨q.val,hq,rfl⟩
    · rw [ite_eq_right hq] at hx
      change Live (encode 4286578688 _) at hx
      rw [Live,encode_high,score_neg_inf] at hx
      omega
  · rintro ⟨i,hi,rfl⟩
    refine ⟨⟨i,by omega⟩,?_⟩
    dsimp only
    rw [ite_eq_left hi]
    rfl

theorem ExpertRounds.top (h : ExpertRounds s gs rs) (hg : ∀ g ∈ gs, g < 8) (hd : gs.Nodup)
    (hf : FiniteScores 256 s) : Top (pool gs) (fun i => encode (s i) i) (indices rs) := by
  have small (i) (hi : i ∈ pool gs) : i < 256 := by
    have := hg _ (mem_pool.mp hi)
    omega
  obtain ⟨hn,a,b,c,d,rfl,h⟩ := h
  have horder (q : Fin 32) := order4_spec (candidate_fit s a q) (candidate_fit s b q)
    (candidate_fit s c q) (candidate_fit s d q)
  have candidate_mem (q : Fin 32) (x : Nat) :
      x ∈ order4 (candidate s a q) (candidate s b q) (candidate s c q) (candidate s d q) ↔
      ∃ g ∈ [a,b,c,d], candidate s g q = x := by
    rw [(horder q).1]
    exact List.mem_map (f := fun g => candidate s g q) (l := [a,b,c,d])
  refine (h.ranked (s := s) (domain := pool [a,b,c,d])
    (fun i hi => (small i hi).le.trans (by decide))
    (fun i hi => finite_live (hf i (small i hi)).1 (hf i (small i hi)).2)
    (by rw [hn,pool_card hd]; simp) (fun _ => ⟨reset_lt _,reset_dead _⟩) ?_ ?_).1
  · intro q
    refine ⟨by simp [order4],fun x hx => ?_,?_⟩
    · obtain ⟨g,_,rfl⟩ := (candidate_mem q x).mp hx
      exact candidate_fit _ _ _
    · apply List.Pairwise.imp _ ((horder q).2 ?_)
      · exact fun h _ => h
      apply hd.map_on (f := fun g => candidate s g q)
      intro i hi j hj h
      have := hg i hi
      have := hg j hj
      have eq : 32*i+q.val = 32*j+q.val :=
        encode_inj (by omega) (by omega) h
      omega
  intro x _
  simp only [candidate_mem,mem_pool]
  constructor
  · rintro ⟨q,g,hg',rfl⟩
    exact ⟨32*g+q.val, by rwa [show (32*g+q.val)/32 = g by omega],by
      rw [candidate,ite_eq_left (hg _ hg')]⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨⟨i%32,by omega⟩,i/32,hi,?_⟩
    rw [candidate,ite_eq_left (hg _ hi)]
    dsimp only
    rw [Nat.div_add_mod]

/-- The real values in the two nonnegative magnitude fields preserve word order. -/
private theorem magnitude_mono {a b : Nat} (h : a ≤ b) :
    let sig (z : Nat) := ((if z/2^23 = 0 then 0 else 2^23) + z%2^23 : Nat)
    let exp (z : Nat) := (max (z/2^23) 1 : Nat) - (150 : ℤ)
    (sig a : ℝ) * 2^(exp a) ≤ (sig b : ℝ) * 2^(exp b) := by
  intro sig exp
  have he : exp a ≤ exp b := by unfold exp; omega
  rcases he.eq_or_lt with he|he
  · rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    unfold exp at he
    unfold sig
    split_ifs <;> omega
  have hs : sig a ≤ 2 * sig b := by
    unfold exp at he
    unfold sig
    split_ifs <;> omega
  calc
    (sig a : ℝ) * 2^(exp a) ≤ (2 * (sig b : ℝ)) * 2^(exp a) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (sig b : ℝ) * 2^(exp a+1) := by rw [zpow_add₀ two_ne_zero,zpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)

/-- The packed order implies ordinary numerical order for finite words.
`encode_lt_iff` gives the exact tie break, including the distinct encodings of signed zero. -/
theorem numeric_order {i j : Nat} (hi : i ≤ 65535) (hj : j ≤ 65535)
    (hx : x < 2^32) (hy : y < 2^32) (hfx : (f32.ex false x).fin = true)
    (hfy : (f32.ex false y).fin = true) (h : encode x i < encode y j) :
    ((f32.ex false x).toRat : ℝ) ≤ ((f32.ex false y).toRat : ℝ) := by
  obtain ⟨s,hs,_,ex⟩ := f32_raw rfl (f32_magnitude hfx)
  obtain ⟨t,ht,_,ey⟩ := f32_raw rfl (f32_magnitude hfy)
  change x % 2^32 = (if s then 2^31 else 0) + x % 2^31 at hs
  change y % 2^32 = (if t then 2^31 else 0) + y % 2^31 at ht
  rw [encode_lt_iff hi hj,score_eq hx,score_eq hy] at h
  rw [ex,ey,num_value,num_value]
  cases s <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,
    Nat.cast_one,div_one] at hs ht ⊢
  · exact magnitude_mono (show x%2^31 ≤ y%2^31 by split_ifs at h <;> omega)
  · split_ifs at h <;> omega
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · exact neg_le_neg (magnitude_mono (show y%2^31 ≤ x%2^31 by split_ifs at h <;> omega))

variable {pairs : Nat → List (Offers × Offers)} {groups experts : List (Offers × Offers)}

/-- No assumption on any floating-point result, including NaNs. Group 8 is a padding lane. -/
theorem ranges (hg : GroupRounds t groups) (he : ExpertRounds s (indices groups) experts) :
    (indices groups).length = 4 ∧ (∀ i ∈ indices groups, i ≤ 8) ∧
    (indices experts).length = 8 ∧ ∀ i ∈ indices experts, i/32 ∈ indices groups :=
  ⟨by simp [indices,hg.1],hg.bound,by simp [indices,he.1],he.mem hg.bound⟩

/-- Selection from the model's warp operands. On finite biased scores and finite
rounded group sums, two winners per group supply its sum, four distinct
groups supply 128 experts, and the eight winning IDs are distinct. -/
theorem routing
    (hp : ∀ g < 8, PairRounds s g (pairs g) ∧
      (AluOp.flt .add f32 1 .rn true false).gives
        ((pairs g).map fun r => unscore (reduxOf (.max 32 false) 0 r.1)) (t g))
    (hg : GroupRounds t groups) (he : ExpertRounds s (indices groups) experts)
    (hs : FiniteScores 256 s) (ht : FiniteScores 8 t) :
    (∀ g < 8, (indices (pairs g)).length = 2 ∧
      Top (pool [g]) (fun i => encode (s i) i) (indices (pairs g)) ∧
      (AluOp.flt .add f32 1 .rn true false).gives ((indices (pairs g)).map s) (t g)) ∧
    (indices groups).length = 4 ∧ (indices groups).Nodup ∧
    Top (Finset.range 8) (fun i => encode (t i) i) (indices groups) ∧
    (pool (indices groups)).card = 128 ∧
    (indices experts).length = 8 ∧ (indices experts).Nodup ∧
    Top (pool (indices groups)) (fun i => encode (s i) i) (indices experts) := by
  have h₄ := hg.top ht
  have h₈ := he.top (fun _ hi => Finset.mem_range.mp (h₄.mem _ hi)) h₄.nodup hs
  have lengths := ranges hg he
  refine ⟨?_,lengths.1,h₄.nodup,h₄,?_,lengths.2.2.1,h₈.nodup,h₈⟩
  · intro g h
    obtain ⟨hr,ha⟩ := hp g h
    obtain ⟨top,hsum⟩ := hr.top h hs
    rw [hsum] at ha
    exact ⟨by simp [indices,hr.1],top,ha⟩
  · rw [pool_card h₄.nodup,lengths.1]

#print axioms numeric_order
#print axioms ranges
#print axioms routing

end Lachesis.Router.Key
