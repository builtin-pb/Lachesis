import Kernels.AllReduce.Clear.Loop

/-! # Which lanes enter a clear loop

Count zero or one leaves the second loop idle. The only lengths that matter are those selected by the count. Each dimension comes from a 32-bit operation even before the reply to its load has been established. -/

namespace Lachesis.AllReduce.Clear
open Front Lachesis.Flow Push

def start (second : Bool) : Nat := if second then 627 else 99

def Lane.first (L : Lane) : Nat := 896*L.x+(128*L.y+L.u)
def Lane.parts (L : Lane) : Nat := L.w.first.get 3 % 2^32
def Lane.due (L : Lane) (p : Bool) : Nat := L.w.lengths.get p.toNat % 2^32
def Lane.count (L : Lane) (p : Bool) : Nat :=
  if p.toNat < L.parts then (L.due p+15)/16 else 0
def Lane.width (L : Lane) : Nat := L.w.first.get 2 % 2^32 / L.parts
def Lane.part (L : Lane) (p : Bool) : Nat :=
  (L.w.first.get 3 * (L.w.first.get 1 % 256) + p.toNat)%2^32
def Lane.base (L : Lane) (p : Bool) : Nat := L.width * L.part p

variable {S : Launches} {t : S.Thread} {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {L : Lane} {second : Bool} {i : Nat}

theorem Lane.count_le (L : Lane) (s : Bool) : L.count s ≤ 2^28 := by
  unfold Lane.count Lane.due
  split <;> omega

theorem Lane.width_lt (L : Lane) : L.width < 2^32 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))

def Lane.beginRegs (L : Lane) := fields L.C L.r L.n L.x L.y L.u L.w

def divide (s : Bool) : Nat := if s then 629 else 101
def build (s : Bool) : Nat := if s then 635 else 107

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem active (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (p : T.Walk i i (start second) 0 L.beginRegs []) :
    T.Walk i (i+2) (if second.toNat < L.parts then divide second else finish second) 0
      L.beginRegs [] := by
  cases second
  · have p := p.alu (ns := [L.w.first.get 3,0]) (w := ind (L.parts = 0)) h rfl rfl rfl rfl rfl
      (by rw [a_eq]; rfl)
    have p := p.branch (w := ind (L.parts = 0)) h rfl rfl rfl
    split
    next lt =>
      change 0 < L.parts at lt
      rw [ite_eq_left (ind_zero (Nat.ne_of_gt lt))] at p
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    next ge =>
      change ¬0 < L.parts at ge
      have nn : ind (L.parts = 0) ≠ 0 := ind_ne.mpr (by omega)
      rw [ite_eq_right nn] at p
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · have p := p.alu (ns := [L.w.first.get 3,2]) (w := ind (L.parts < 2)) h rfl rfl rfl rfl rfl
      (by rw [a_ltu]; rfl)
    have p := p.branch (w := ind (L.parts < 2)) h rfl rfl rfl
    split
    next lt =>
      change 1 < L.parts at lt
      have nn : ¬L.parts < 2 := by omega
      rw [ite_eq_left (ind_zero nn)] at p
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    next ge =>
      change ¬1 < L.parts at ge
      have nn : ind (L.parts < 2) ≠ 0 := ind_ne.mpr (by omega)
      rw [ite_eq_right nn] at p
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

def Lane.chosen (L : Lane) (s : Bool) : Regs :=
  (if s then 586 else 97,L.count s)::L.beginRegs

theorem select (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hi : L.first < 2^32) (hs : second.toNat < L.parts)
    (p : T.Walk i i (divide second) 0 L.beginRegs []) :
    T.Walk i (i+6) (if L.first < L.count second then build second else finish second)
      0 (L.chosen second) [] := by
  have hd : L.due second < 2^32 := Nat.mod_lt _ (by decide)
  have hl := L.count_le second
  let c := L.count second
  let d := L.due second
  let v := L.w.lengths.get second.toNat
  have he : c = (d + 15) / 16 := ite_eq_left hs
  have eq : v % 2^32 = d := rfl
  cases second
  all_goals
    have p := p.alu (ns := [v]) (w := d) h rfl rfl rfl rfl rfl (by rw [a_cvt,eq]; omega)
    have p := p.alu (ns := [d,15]) (w := d+15) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
    have p := p.alu (ns := [d+15,4]) (w := c) h rfl rfl rfl rfl rfl
      (by rw [a_shr_div (P := 16) rfl,Nat.mod_eq_of_lt (by omega)]; exact he.symm)
    have p := p.alu (ns := [c]) (w := c) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
    have p := p.alu (ns := [L.first,c]) (w := ind (c ≤ L.first)) h rfl rfl rfl rfl rfl
      (by rw [a_geu,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega)])
    have p := p.branch (w := ind (c ≤ L.first)) h rfl rfl rfl
    split
    next lt =>
      change L.first < c at lt
      rw [ite_eq_left (ind_zero (Nat.not_le.mpr lt))] at p
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    next ge =>
      change ¬L.first < c at ge
      have nn : ind (c ≤ L.first) ≠ 0 := ind_ne.mpr (by omega)
      rw [ite_eq_right nn] at p
      exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem prepare (H : History S L.C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hs : second.toNat < L.parts)
    (p : T.Walk i i (build second) 0 (L.chosen second) []) :
    ∃ j, j ≤ i+7 ∧ T.Walk i j (head second) 0 (L.live second (L.base second) (L.count second) L.first) [] := by
  let u := L.w.first.get 1 % 256
  let k := L.part second
  let a := L.base second
  have hk : k < 2^32 := Nat.mod_lt _ (by decide)
  have ok : (AluOp.div 32 false).unspec [L.w.first.get 2,L.w.first.get 3] = none := by
    rw [AluOp.unspec,ite_eq_right (show L.w.first.get 3 % 2^32 ≠ 0 from Nat.ne_of_gt (Nat.zero_lt_of_lt hs))]
  cases second
  all_goals
    have p := p.alu (ns := [L.w.first.get 1,255]) (w := u) h rfl rfl rfl rfl rfl
      (a_low (k := 8) rfl (by decide))
    first
    | have p := p.alu (ns := [L.w.first.get 3,u]) (w := k) h rfl rfl rfl rfl rfl rfl
    | have p := p.alu (ns := [L.w.first.get 3,u,1]) (w := k) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [L.w.first.get 2,L.w.first.get 3]) (w := L.width) h rfl rfl rfl rfl ok rfl
    have p := p.alu (ns := [L.width,k]) (w := a) h rfl rfl rfl rfl rfl (a_wide L.width_lt hk)
    have p := p.alu (ns := [L.C.buffer L.r L.r,a]) (w := (L.C.buffer L.r L.r+a)%2^64)
      h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [3*L.C.size,18446744073709551600]) (w := 3*L.C.size-16)
      h rfl rfl rfl rfl rfl (lastStart H)
    try have p := p.alu (ns := [L.first]) (w := L.first) h rfl rfl rfl rfl rfl rfl
    refine ⟨_,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
    omega

end Lachesis.AllReduce.Clear
