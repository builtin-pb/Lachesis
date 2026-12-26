import Kernels.TopkMask.RadixRecords
import Kernels.TopkMask.RadixTiming

/-! # The warp sites prescribed by the host

Index sites from zero at each launch. A turn ends after either two
barriers, or 106 barriers and five shuffles. Reserve all three final
sites even for a block which will not need the last one. The row's
k, CTA group and shape suffice to compute every site. -/

namespace Lachesis.TopkMask.Sites
open Front
variable {S : Launches}

def ordinary (l : KLaunch) (g i : Nat) := decide (k l (row l g i) < vocab l)

def width (l : KLaunch) (g i : Nat) :=
  if row l g i < rows l then (if ordinary l g i then 111 else 2) else 3

def base (l : KLaunch) (g : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => base l g i + width l g i

def selectPC (n : Nat) :=
  if n < 4 then [Site.keys,Site.seed,Site.startWait,Site.aux][n]?.getD 0
  else if n < 104 then Radix.barPC ((n-4)%25)
  else if n = 104 then Site.pivot
  else if n < 110 then Site.shuffle (n-105)
  else Site.totals

def localPC (l : KLaunch) (g i n : Nat) :=
  if row l g i < rows l then
    if ordinary l g i then selectPC n else Site.copyWait+n
  else [Site.last,Site.flag,Site.cleared][n]?.getD 0

variable (l : KLaunch) (g : Nat)

theorem growing : StrictMono (base l g) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [base]
  unfold width
  split_ifs <;> omega

open Classical in
noncomputable def site (m : Nat) : Nat :=
  if h : ∃ i, base l g i ≤ m ∧ m < base l g (i+1) then
    localPC l g h.choose (m-base l g h.choose)
  else 0

theorem at_turn (i n : Nat) (hn : n < width l g i) :
    site l g (base l g i + n) = localPC l g i n := by
  have h : ∃ j, base l g j ≤ base l g i + n ∧ base l g i + n < base l g (j+1) :=
    ⟨i,by omega,by rw [base]; omega⟩
  have eq : h.choose = i := by
    obtain ⟨a,b⟩ := h.choose_spec
    have upper : base l g i + n < base l g (i+1) := by rw [base]; omega
    have p := (growing l g).lt_iff_lt.mp (lt_of_le_of_lt a upper)
    have q := (growing l g).lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right (base l g i) n) b)
    omega
  rw [site, dite_eq_left h, eq, Nat.add_sub_cancel_left]

noncomputable def sites (t : S.Thread) := site S.launches[t.1].ℓ (t.2.1.val/3)

theorem same (t u : S.Thread) (hl : t.1 = u.1) (hb : t.2.1.val = u.2.1.val) :
    sites t = sites u := by
  unfold sites
  rw [hb]
  exact congrArg (fun κ : Fin S.launches.length => site S.launches[κ].ℓ (u.2.1.val/3)) hl

theorem uniform (t u : S.Thread) (hl : t.1 = u.1) (hb : t.2.1.val = u.2.1.val)
    (_ : t.2.2.val/32 = u.2.2.val/32) : sites t = sites u := same t u hl hb

theorem scan_pc (d b : Nat) (hd : d < 4) (hb : b < 25) :
    selectPC (4+25*d+b) = Radix.barPC b := by
  have eq : (4+25*d+b-4)%25 = b := by omega
  rw [selectPC, ite_eq_right (by omega), ite_eq_left (by omega), eq]

theorem shuffle_pc (i : Nat) (hi : i < 5) :
    selectPC (104+1+i) = Site.shuffle i := by
  rw [selectPC, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  unfold Site.shuffle
  omega

end Lachesis.TopkMask.Sites
#print axioms Lachesis.TopkMask.Sites.at_turn
