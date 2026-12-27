import Kernels.SparseAttention.CancelNames
import Kernels.FA4Causal.Ring.Induction

/-! # A named barrier's participants and per-thread turns

A named barrier follows its warp meeting, so the arrival and wait are
the singleton stages 2 and 3. Count these records before a given
instruction. Even in a partial execution, an arrival with a positive
count has a preceding wait in the same thread. -/

namespace Lachesis.SparseAttention.Named
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d}
  {t s : Thread k} {i j c n : Nat} {b : Bar} {r : Rec} {u v : Val}

def Member (t : Thread k) : Bar → Prop
  | .start => t.2.val < 384
  | .all => t.2.val < 128
  | .even => t.2.val < 128 ∧ wp t % 2 = 0
  | .odd => t.2.val < 128 ∧ wp t % 2 = 1

def seat (t : Thread k) : Bar → Nat
  | .start | .all => t.2.val
  | .even | .odd => 32*(wp t/2)+ln t

theorem Member.lt (h : Member t b) : seat t b < b.size := by
  cases b <;> simp [seat,Member,Bar.size,Bar.count,wp,ln] at * <;> omega

theorem Member.inj (h : Member t b) (g : Member s b) (hc : t.1.val = s.1.val)
    (same : seat t b = seat s b) : t = s := by
  refine Prod.ext (Fin.ext hc) (Fin.ext ?_)
  cases b <;> simp only [seat,Member,wp,ln] at * <;> omega

def arrival (c : Nat) (b : Bar) (u : Val) : Ev Loc :=
  .acc ⟨[.bar c b.id], .rmw (.strong (.relaxed,.release) .cta)
    (.bar (b.count,none) 0 b.size 1) none u⟩

def passage (c : Nat) (b : Bar) (u v : Val) : Ev Loc :=
  .acc ⟨[.bar c b.id], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩

def Mark (c : Nat) (b : Bar) (r : Rec) (u v : Val) : Prop :=
  r.own[2]? = some [arrival c b u] ∧ r.own[3]? = some [passage c b u v]

open Classical in
noncomputable def marked (c : Nat) (b : Bar) (r : Rec) : Bool := decide (∃ u v, Mark c b r u v)

theorem marked_iff : marked c b r = true ↔ ∃ u v, Mark c b r u v := by
  simp [marked]

noncomputable def turn (rs : List Rec) (c : Nat) (b : Bar) (i : Nat) :=
  (rs.take i).countP (marked c b)

theorem turn_succ {rs : List Rec} (hr : rs[i]? = some r) (site : Mark c b r u v) :
    turn rs c b (i+1) = turn rs c b i + 1 := by
  rw [turn,turn,List.take_add_one,hr,List.countP_append]
  simp [marked_iff.mpr ⟨u,v,site⟩]

theorem turn_mono {rs : List Rec} (le : i ≤ j) : turn rs c b i ≤ turn rs c b j :=
  (List.take_sublist_take_left le).countP_le

theorem previous {rs : List Rec} (eq : turn rs c b i = n+1) :
    ∃ j < i, turn rs c b j = n ∧ ∃ r u v, rs[j]? = some r ∧ Mark c b r u v := by
  induction i with
  | zero => simp [turn] at eq
  | succ i ih =>
    by_cases hit : ∃ r, rs[i]? = some r ∧ marked c b r = true
    · obtain ⟨r,hr,h⟩ := hit
      obtain ⟨u,v,m⟩ := marked_iff.mp h
      rw [turn_succ hr m] at eq
      exact ⟨i,by omega,Nat.succ.inj eq,r,u,v,hr,m⟩
    have skip : turn rs c b (i+1) = turn rs c b i := by
      rw [turn,turn,List.take_add_one,List.countP_append]
      cases hr : rs[i]? with
      | none => simp
      | some r =>
        have miss := Bool.eq_false_iff.mpr (fun h => hit ⟨r,hr,h⟩)
        simp [miss]
    obtain ⟨j,lt,more⟩ := ih (skip.symm.trans eq)
    exact ⟨j,by omega,more⟩

structure At (H : History k d) (c : Nat) (b : Bar) (t : Thread k) (i : Nat) (u v : Val) : Prop where
  block : t.1.val = c
  member : Member t b
  found : ∃ r, (H.runs t)[i]? = some r ∧ Mark c b r u v

theorem At.unique {u' v' : Val} (a : At H c b t i u v) (z : At H c b t j u' v')
    (eq : turn (H.runs t) c b i = turn (H.runs t) c b j) : i = j := by
  obtain ⟨_,hr,hm⟩ := a.found
  obtain ⟨_,hr',hm'⟩ := z.found
  rcases Nat.lt_trichotomy i j with lt | e | lt
  · have h := turn_mono (rs := H.runs t) (c := c) (b := b) lt
    rw [turn_succ hr hm] at h
    omega
  · exact e
  · have h := turn_mono (rs := H.runs t) (c := c) (b := b) lt
    rw [turn_succ hr' hm'] at h
    omega

def plan (H : History k d) (c : Nat) (b : Bar) : Ring.Plan Unit H.E where
  dom _ := True
  mode _ := .bar b.count b.size
  arr _ n p a := ∃ t i u v, At H c b t i u v ∧ turn (H.runs t) c b i = n ∧
    seat t b = p ∧ H.X.ev a = .own t (t,i) 2 (arrival c b u)
  wait _ m q := ∃ t i u v, At H c b t i u v ∧ turn (H.runs t) c b i + 1 = m ∧
    H.X.ev q = .own t (t,i) 3 (passage c b u v)

/-- The coverage obligation is local to one execution event. -/
def Covered (H : History k d) (c : Nat) (b : Bar) : Prop :=
  ∀ e, H.X.In e (.bar c b.id) → ¬H.X.IsInit e → ∃ t i u v, At H c b t i u v ∧
    (H.X.ev e = .own t (t,i) 2 (arrival c b u) ∨ H.X.ev e = .own t (t,i) 3 (passage c b u v))

end Lachesis.SparseAttention.Named
