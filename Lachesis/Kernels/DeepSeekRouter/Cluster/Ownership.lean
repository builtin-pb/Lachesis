import Kernels.DeepSeekRouter.Cluster.Trace
import Kernels.DeepSeekRouter.Cluster.Ranges

/-! # Bounds and unique positions inside one lane's stores -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {k : KLaunch}
    {t : S.Thread} {V : Values k} {weight : Nat → Nat}
    {i l p j m q v w : Nat} {x : Arr}

def written (k : KLaunch) (V : Values k) (x : Arr) :=
  match x with
  | .batch | .limit => upTo k V.expert 256
  | .tokenAt => first k V.expert 256
  | _ => x.length k

theorem written_le (k : KLaunch) (V : Values k) (x : Arr) :
    written k V x ≤ x.length k := by
  cases x with
  | batch | limit => exact V.fits
  | tokenAt => exact (Nat.mul_le_mul_right (tile k) V.fits).trans (Nat.le_succ _)
  | _ => exact le_rfl

namespace Trace

theorem padding_range {R : Trace t V weight} {n : Nat}
    (op : (i,.padding j p n) ∈ R.zs) (lane : l < n) :
    stop k V.expert (tid t) ≤ p+l ∧ p+l < first k V.expert (tid t+1) := by
  obtain ⟨⟨_,live⟩,_,lo,hi⟩ := R.tile.valid _ op
  exact V.pad_range live lo hi lane

theorem padding_tile {R : Trace t V weight} {n : Nat} (ht : 0 < Router.tile k)
    (op : (i,.padding j p n) ∈ R.zs) (lane : l < n) :
    (p+l)/Router.tile k = upTo k V.expert (tid t)+j := by
  obtain ⟨⟨_,live⟩,_,lo,hi⟩ := R.tile.valid _ op
  exact V.pad_tile ht live lo hi lane

variable {V : Values A.ℓ} {R : Trace t V weight}

theorem Origin.bounds (src : R.Origin i l x p v) (H : History g S A B) (ht : t.1.val = 1) :
    x ≠ .logits ∧ x ≠ .bias ∧ p < written A.ℓ V x := by
  have e := (limits H ht).2
  cases src with
  | weightStore active => exact ⟨by decide,by decide,active⟩
  | forward active => exact ⟨by decide,by decide,active⟩
  | inverse active valid =>
    exact ⟨by decide,by decide,(V.place_before active H.contract.tokens.2 valid).trans_le
      ((V.stop_le (tile_pos H.contract)).trans (V.end_le valid))⟩
  | padded => exact ⟨by decide,by decide,Nat.zero_lt_one⟩
  | tiles => exact ⟨by decide,by decide,Nat.zero_lt_one⟩
  | batch op => exact ⟨by decide,by decide,V.tiles_lt e (R.tile.valid _ op).2⟩
  | limit op => exact ⟨by decide,by decide,V.tiles_lt e (R.tile.valid _ op).2⟩
  | pad op lane =>
    exact ⟨by decide,by decide,(padding_range (R := R) op lane).2.trans_le (V.end_le e)⟩

theorem apart {e f r : Nat} (c : Call g A B)
    (live : first A.ℓ V.expert e ≤ r) (end_ : r < stop A.ℓ V.expert e)
    (lo : stop A.ℓ V.expert f ≤ r) (hi : r < first A.ℓ V.expert (f+1)) : False := by
  rcases le_or_gt e f with h|h
  · obtain he|rfl := h.lt_or_eq
    · have := V.separated (tile_pos c) he
      have : first A.ℓ V.expert f ≤ stop A.ℓ V.expert f := Nat.le_add_right _ _
      omega
    · omega
  · have : first A.ℓ V.expert (f+1) ≤ first A.ℓ V.expert e :=
      Nat.mul_le_mul_right _ (V.up_mono h)
    omega

private theorem no_alias {n : Nat} (c : Call g A B)
    (act : slot t < 8*rows A.ℓ) (ok : V.expert (slot t) < 256)
    (op : (i,.padding j p n) ∈ R.zs) (lane : l < n)
    (eq : V.place (slot t) = p+l) : False := by
  obtain ⟨lo,hi⟩ := padding_range (R := R) op lane
  rw [← eq] at lo hi
  exact apart c (V.place_after _) (V.place_before act c.tokens.2 ok) lo hi

private theorem same_pad {i' j' l' p' n n' : Nat} (c : Call g A B)
    (a : (i,.padding j p n) ∈ R.zs) (ha : l < n)
    (b : (i',.padding j' p' n') ∈ R.zs) (hb : l' < n')
    (eq : p+l = p'+l') : i = i' ∧ l = l' := by
  have aa := padding_tile (R := R) (tile_pos c) a ha
  have bb := padding_tile (R := R) (tile_pos c) b hb
  rw [eq,bb] at aa
  obtain rfl : j' = j := Nat.add_left_cancel aa
  obtain ⟨active,_,lo,hi⟩ := R.tile.valid _ a
  have uniq := R.tile.padding _ active (p+l) (by omega) (by omega)
  have same : (i,p,n) = (i',p',n') :=
    uniq.unique ⟨a,by dsimp; omega,by dsimp; omega⟩ ⟨b,by dsimp; omega,by dsimp; omega⟩
  simp only [Prod.mk.injEq] at same
  omega

theorem Origin.unique (a : R.Origin i l x p v) (b : R.Origin j m x q w)
    (c : Call g A B) (eq : p = q) : i = j ∧ l = m := by
  cases a with
  | weightStore => cases b; exact ⟨rfl,rfl⟩
  | forward => cases b; exact ⟨rfl,rfl⟩
  | padded => cases b; exact ⟨rfl,rfl⟩
  | tiles => cases b; exact ⟨rfl,rfl⟩
  | inverse active valid =>
    cases b with
    | inverse => exact ⟨rfl,rfl⟩
    | pad op lane => exact (no_alias (R := R) c active valid op lane eq).elim
  | batch h =>
    cases b with
    | batch h' =>
      cases Nat.add_left_cancel eq
      exact ⟨(R.tile.batch _ (R.tile.valid _ h)).unique h h',rfl⟩
  | limit h =>
    cases b with
    | limit h' =>
      cases Nat.add_left_cancel eq
      exact ⟨(R.tile.limit _ (R.tile.valid _ h)).unique h h',rfl⟩
  | pad h lane =>
    cases b with
    | inverse active valid => exact (no_alias (R := R) c active valid h lane eq.symm).elim
    | pad h' lane' => exact same_pad (R := R) c h lane h' lane' eq

end Trace
end Lachesis.Router.Cluster
