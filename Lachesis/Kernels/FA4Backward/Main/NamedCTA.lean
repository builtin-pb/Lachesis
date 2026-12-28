import Kernels.FA4Backward.Main.Shape
import Kernels.FA4Backward.Main.NamedEvents

/-! # Seat and phase labels of the counted CTA barriers

Use the ordinal of the action in the script, even when only part of
a meeting has happened. The phase counts previous visits to this ID
in that same script. The offset makes each participating interval
of thread IDs start at seat zero. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : BarId} {c i j p m : Nat} {w : Bool}
  {a q : H.E} {l : Word}

def loc (c : Nat) (b : BarId) : Place := (some 1,.bar c b)

def size (b : BarId) := (Word.namedMode b).slots

def lo (b : BarId) : Nat :=
  if b.val = 1 then 256 else if b.val = 2 ∨ b.val = 3 then 128 else 0

structure Seat (t : S.Thread) (b : BarId) : Prop where
  which : b.val ∈ [1,2,3,4,5]
  low : lo b ≤ tid t
  high : tid t < lo b + size b

def Tag (D : Setup S) (t : S.Thread) (b : BarId) (i : Nat) (w : Bool) : Prop :=
  (w = false → b = 5) ∧ ∃ pc, (actions D t)[i]? = some (.barrier t pc b (size b) w)

open Classical in
noncomputable def phase (D : Setup S) (t : S.Thread) (b : BarId) : Nat → Nat
  | 0 => 0
  | i+1 => phase D t b i + if ∃ w, Tag D t b i w then 1 else 0

structure Visit (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (b : BarId) (i : Nat) (w : Bool) : Prop where
  tag : Tag D t b i w
  seen : ∃ pc m r, (H.runs t)[pos t i]? = some r ∧
    shape t (.barrier t pc b (size b) w) m r ∧ r.fails = false

def arrive (c : Nat) (b : BarId) (u : Val) : Ev Place :=
  .acc ⟨[loc c b],.rmw (.strong (.relaxed,.release) .cta)
    (.bar (size b,none) 0 (size b) 1) none u⟩

def waitFor (c : Nat) (b : BarId) (u v : Val) : Ev Place :=
  .acc ⟨[loc c b],.read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩

def Arr (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) :
    Word → Nat → Nat → H.E → Prop
  | .mb .., _, _, _ => False
  | .bar c b, m, k, a =>
    ∃ t : S.Thread, ∃ i w u, Active D t ∧ block t = c ∧ Seat t b ∧ tid t - lo b = k ∧
      Visit D H pos t b i w ∧ phase D t b i = m ∧ H.X.ev a = .own t (t,pos t i) 2 (arrive c b u)

def Wait (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) :
    Word → Nat → H.E → Prop
  | .mb .., _, _ => False
  | .bar c b, m, q =>
    ∃ t : S.Thread, ∃ i u v, Active D t ∧ block t = c ∧ Seat t b ∧
      Visit D H pos t b i true ∧ phase D t b i + 1 = m ∧
      ownAt H.runs t (pos t i) 2 0 = some (arrive c b u) ∧
      H.X.ev q = .own t (t,pos t i) 3 (waitFor c b u v)

theorem Arr.words (h : Arr D H pos l m p a) : ∃ c b, l = .bar c b := by
  cases l
  · exact False.elim h
  · exact ⟨_,_,rfl⟩

theorem Wait.words (h : Wait D H pos l m q) : ∃ c b, l = .bar c b := by
  cases l
  · exact False.elim h
  · exact ⟨_,_,rfl⟩

theorem Visit.lt (v : Visit D H pos t b i w) (lt : i < j) :
    phase D t b i < phase D t b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [phase]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
    · rw [ite_eq_left (show ∃ w, Tag D t b i w from ⟨_,v.tag⟩)]; omega
    exact lt_of_lt_of_le (ih h) (Nat.le_add_right ..)

theorem previous (h : phase D t b i = m+1) :
    ∃ j < i, (∃ w, Tag D t b j w) ∧ phase D t b j = m := by
  induction i with
  | zero => simp [phase] at h
  | succ i ih =>
    rw [phase] at h
    split at h
    · next v => exact ⟨i,by omega,v,by omega⟩
    obtain ⟨j,hj,hv⟩ := ih h
    exact ⟨j,by omega,hv⟩

theorem Visit.raw (h : Visit D H pos t b i w) :
    ∃ pc m u, (H.runs t)[pos t i]? = some
      ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=m} full b.val false u ++
        counted t b (size b) w u,[]⟩ := by
  obtain ⟨pc,m,r,hr,⟨⟨u,rfl⟩,_⟩,ok⟩ := h.seen
  have pass := (sync_pass (simple_counted u)).mp ok
  simp only [sync,pass,↓reduceIte] at hr
  exact ⟨pc,m,u,hr⟩

theorem weight (ht : Active D t) : Lachesis.weight (S.prog.env t) = 1 := by
  have hw : (job t).ℓ.nthreads % 32 = 0 := by rw [ht.threads]
  rw [Lachesis.weight,History.full_peers hw]
  split <;> rfl

theorem Visit.stages (h : Visit D H pos t b i true) (ht : Active D t) :
    ∃ u v, ownAt H.runs t (pos t i) 2 0 = some (arrive (block t) b u) ∧
      ownAt H.runs t (pos t i) 3 0 = some (waitFor (block t) b u v) := by
  obtain ⟨pc,m,u,hr⟩ := h.raw
  simp only [counted,bar_slot,ht.launch,weight ht] at hr
  exact ⟨u.own 2,u.own 3,by rw [ownAt,hr]; rfl,by rw [ownAt,hr]; rfl⟩

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.Visit.stages
