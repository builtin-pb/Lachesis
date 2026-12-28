import Kernels.SpeculativeTree.ChunkSum

/-! # Two 32-input exclusive scans

The lane index l is local even for the first scan. This keeps the
alignment tests and pairing explicit. An upward add is written smaller
lane first by commutativity on words in [+0,+∞]. In the downward add
the old carry is the left operand, exactly as in exclusive. -/

namespace Lachesis.SpeculativeTree.Fine
open Chunk (weights base sum_word balanced_le sequential_le residual_le)

def up (f : Nat → Nat) : Nat → Nat → Nat
  | 0,l => f l
  | k+1,l =>
    if (l+1)%(2*2^k) = 0 then fp .add (up f k (l-2^k)) (up f k l)
    else up f k l

def down (f : Nat → Nat) : Nat → Nat → Nat
  | 0,l => if l = 31 then 0 else up f 5 l
  | k+1,l =>
    let m := 2^(4-k)
    if (l+1)%(2*m) = 0 then fp .add (down f k l) (down f k (l-m))
    else if (l+1)%(2*m) = m then down f k (l+m)
    else down f k l

theorem up_le {f : Nat → Nat} (hf : ∀ i, f i ≤ 0x7f800000) (k l : Nat) :
    up f k l ≤ 0x7f800000 := by
  induction k generalizing l with
  | zero => exact hf l
  | succ k ih =>
    rw [up]
    split
    · exact (sum_word (ih _) (ih _)).1
    · exact ih l

theorem down_le {f : Nat → Nat} (hf : ∀ i, f i ≤ 0x7f800000) (k l : Nat) :
    down f k l ≤ 0x7f800000 := by
  induction k generalizing l with
  | zero =>
    rw [down]
    split
    · decide
    · exact up_le hf _ _
  | succ k ih =>
    rw [down]
    dsimp only
    split
    · exact (sum_word (ih _) (ih _)).1
    · split <;> exact ih _

theorem balanced_shift (f : Nat → Nat) (a h j : Nat) :
    balanced (fun i => f (a+i)) h j = balanced f h (a+j) := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih => rw [balanced,balanced,ih,ih,Nat.add_assoc]

theorem exclusive_shift (f : Nat → Nat) (a h l j s : Nat) :
    exclusive (fun i => f (a+i)) l h j s = exclusive f (a+l) h (a+j) s := by
  induction h generalizing j s with
  | zero => rfl
  | succ h ih =>
    rw [exclusive,exclusive,balanced_shift,Nat.add_assoc]
    simp only [Nat.add_lt_add_iff_left]
    split <;> exact ih _ _

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem up_at (f : Nat → Nat) (h a : Nat) (ha : a%2^h = 0) :
    up f h (a+2^h-1) = balanced f h a := by
  induction h generalizing a with
  | zero => rw [up,balanced]; congr 1
  | succ h ih =>
    have hp : 0 < 2^h := by positivity
    rw [pow_succ,Nat.mul_comm] at ha
    have hd : a%2^h = 0 := by rw [← Nat.mod_mod_of_dvd _ (dvd_mul_left _ 2),ha]; simp
    have hd' : (a+2^h)%2^h = 0 := by rw [Nat.add_mod,hd]; simp
    rw [up,balanced,pow_succ,Nat.mul_comm (2^h),
      Nat.sub_add_cancel (by omega),
      show (a+2*2^h)%(2*2^h) = 0 by rw [Nat.add_mod,ha];simp,ite_eq_left rfl,
      show a+2*2^h-1-2^h = a+2^h-1 by omega,
      show a+2*2^h-1 = a+2^h+2^h-1 by omega,ih _ hd,ih _ hd']

private theorem up_still (f : Nat → Nat) (h k l : Nat) (hk : h ≤ k)
    (hn : (l+1)%(2*2^h) ≠ 0) : up f k l = up f h l := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have he : (l+1)%(2*2^k) ≠ 0 := by
      intro he
      have hm := Nat.mod_mod_of_dvd (l+1) (Nat.mul_dvd_mul_left 2 (pow_dvd_pow 2 hk))
      rw [he,Nat.zero_mod] at hm
      exact hn hm.symm
    rw [up,ite_eq_right he,ih]

theorem root (f : Nat → Nat) : up f 5 31 = balanced f 5 0 := up_at f 5 0 rfl

private theorem descend (f : Nat → Nat) {h a l : Nat} (hh : h ≤ 5)
    (ha : a%2^h = 0) (hl : a ≤ l) (he : l < a+2^h)
    (hu : ∀ i, a ≤ i → i+1 < a+2^h → down f (5-h) i = up f 5 i) :
    down f 5 l = exclusive f l h a (down f (5-h) (a+2^h-1)) := by
  induction h generalizing a with
  | zero =>
    rw [exclusive]
    have : l = a := by omega
    rw [this]
    rfl
  | succ h ih =>
    let m := 2^h
    let k := 5-(h+1)
    have hk : k+1 = 5-h := by omega
    have hm : 2^(4-k) = m := by rw [show 4-k=h by omega]
    have hp : 0 < m := by positivity
    rw [pow_succ,Nat.mul_comm (2^h)] at ha hu he
    change a%(2*m) = 0 at ha
    change l < a+2*m at he
    change ∀ i, a ≤ i → i+1 < a+2*m → down f k i = up f 5 i at hu
    have hd : a%m = 0 := by rw [← Nat.mod_mod_of_dvd _ (dvd_mul_left _ 2),ha]; simp
    have hd' : (a+m)%m = 0 := by rw [Nat.add_mod,hd]; simp
    have mod (i : Nat) (h1 : a ≤ i) (h2 : i+1 < a+2*m) :
        (i+1)%(2*m) = i+1-a := by
      conv => lhs; rw [← Nat.add_sub_of_le (show a ≤ i+1 by omega),Nat.add_mod,ha,Nat.zero_add,
        Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    have hi (i : Nat) (h1 : a ≤ i) (h2 : i+1 < a+2*m) (hne : i+1 ≠ a+m) :
        down f (5-h) i = up f 5 i := by
      rw [← hk,down,hm]
      dsimp only
      rw [mod i h1 h2,ite_eq_right (by omega),ite_eq_right (by omega),hu i h1 h2]
    have ht : (a+m-1+1)%(2*m) = m := (mod _ (by omega) (by omega)).trans (by omega)
    rw [exclusive,pow_succ,Nat.mul_comm (2^h)]
    change down f 5 l = if l < a+m then exclusive f l h a (down f k (a+2*m-1))
      else exclusive f l h (a+m) (fp .add (down f k (a+2*m-1)) (balanced f h a))
    split
    · rename_i e
      rw [ih (a:=a) (by omega) hd hl e (by intro i h1 h2;exact hi i h1 (by omega) (by omega)),
        ← hk,down,hm]
      dsimp only
      rw [ht,ite_eq_right (by omega),ite_eq_left rfl,show a+m-1+m = a+2*m-1 by omega]
    · rename_i e
      have hl' : a+m ≤ l := by omega
      have he' : l < a+m+m := by omega
      have hu' (i : Nat) (h1 : a+m ≤ i) (h2 : i+1 < a+m+m) :
          down f (5-h) i = up f 5 i := hi i (by omega) (by omega) (by omega)
      have hb : down f k (a+m-1) = balanced f h a := by
        rw [hu _ (by omega) (by omega),up_still f h 5 _ (by omega) (by rw [ht];omega)]
        exact up_at f h a hd
      rw [ih (a:=a+m) (by omega) hd' hl' he' hu',← hk,down,hm]
      dsimp only
      rw [show a+m+m-1+1=a+2*m by omega,show (a+2*m)%(2*m)=0 by rw [Nat.add_mod,ha];simp,
        ite_eq_left rfl,show a+m+m-1-m=a+m-1 by omega,hb,show a+m+m-1=a+2*m-1 by omega]

theorem leaf (f : Nat → Nat) {l : Nat} (hl : l < 32) : down f 5 l = exclusive f l 5 0 0 := by
  apply descend f (h:=5) (a:=0) le_rfl rfl (Nat.zero_le _) hl
  intro i _ hi
  change down f 0 i = _
  rw [down,ite_eq_right (by omega)]

def part (x : Batch) (b c u j : Nat) := sequential (fun i => weights x b (base c u + i)) j
def four (x : Batch) (b c u : Nat) := part x b c u 4
def lanes (x : Batch) (b c w l : Nat) := four x b c (32*w+l)
def warps (x : Batch) (b c w : Nat) := balanced (four x b c) 5 (32*w)

theorem part_le (x : Batch) (b c u j : Nat) : part x b c u j ≤ 0x7f800000 :=
  sequential_le (fun _ => residual_le ..) _

theorem lanes_le (x : Batch) (b c w l : Nat) : lanes x b c w l ≤ 0x7f800000 := part_le ..

theorem warps_le (x : Batch) (b c w : Nat) : warps x b c w ≤ 0x7f800000 :=
  balanced_le (fun _ => part_le ..) _ _

theorem lanes_root (x : Batch) (b c w : Nat) :
    up (lanes x b c w) 5 31 = warps x b c w := by
  unfold lanes
  rw [root,balanced_shift]
  rfl

def carry (x : Batch) (b c u : Nat) :=
  fp .add (down (lanes x b c (u/32)) 5 (u%32)) (down (warps x b c) 5 (u/32))

theorem carry_le (x : Batch) (b c u : Nat) : carry x b c u ≤ 0x7f800000 :=
  (sum_word (down_le (lanes_le x b c (u/32)) _ _) (down_le (warps_le x b c) _ _)).1

theorem finish (x : Batch) (b c u j : Nat) (hu : u < 1024) (hj : j < 4) :
    fp .add (carry x b c u) (part x b c u (j+1)) =
      inclusive (weights x b) (base c u+j) := by
  have a : (base c u+j)/4096 = c := by unfold base; omega
  have w : (base c u+j)/4%1024 = u := by unfold base; omega
  have v : (base c u+j)%4 = j := by unfold base; omega
  unfold carry lanes
  rw [inclusive,a,w,v,leaf _ (by omega),leaf _ (by omega),exclusive_shift,
    show 32*(u/32)+u%32 = u by omega]
  rfl

end Lachesis.SpeculativeTree.Fine
