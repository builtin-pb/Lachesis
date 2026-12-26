import Kernels.TopkMask.RadixAccess

/-! # Shared conflicts between consecutive block barriers

The scan separates reads and writes. A bin can be modified by several
lanes only in interval 1, where every update is a unit atomic. For the
temporary pair in interval 23 the remaining obligation is the uniqueness
of the store at K705, established by Scanning.one_writer. -/

namespace Lachesis.TopkMask.Radix.Access
open Front
set_option Elab.async false

variable {S : Launches} {t u : S.Thread} {i phase d b pc q o p : Nat}
  {a c : Op Empty .thread} {l : Option Nat × Loc}

theorem word_inj (h : Lane.sharedWord t p = Lane.sharedWord t o) : p = o := by
  have h₀ := congrArg (fun xs : List (Option Nat × Loc) => xs[0]?) h
  have eq : Loc.byte smem (some (t.2.1.val,none)) p = .byte smem (some (t.2.1.val,none)) o :=
    (Prod.mk.inj (Option.some.inj h₀)).2
  exact (Loc.byte.inj eq).2.2

private theorem separate (h : stateWord t p = Lane.sharedWord t o) : False := by
  have h₀ := congrArg (fun xs : List (Option Nat × Loc) => xs[0]?) h
  have eq : Loc.heap 0 (3104*(t.2.1.val/3)+p) = .byte smem (some (t.2.1.val,none)) o :=
    (Prod.mk.inj (Option.some.inj h₀)).2
  cases eq

def unitOp (v : Val) : Op Empty .thread :=
  .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v

private inductive Place (tid b pc o : Nat) (a : Op Empty .thread) : Prop
  | read (quiet : a.writes = false)
      (where_ : (b = 0 ∧ 2048 ≤ o) ∨ (b = 1 ∧ 2080 ≤ o) ∨ b = 2 ∨
        (6 ≤ b ∧ b ≤ 20 ∧ b%2 = 0) ∨ (b = 23 ∧ o < 2056) ∨ (b = 24 ∧ 2056 ≤ o))
  | zero (atBin : b = 0 ∧ o = 4*tid ∧ tid < 256 ∧ pc = 381)
  | add (atBin : b = 1 ∧ o < 1024) (v : Val) (op : a = unitOp v)
  | scan (atLane : 5 ≤ b ∧ b ≤ 21 ∧ b%2 = 1 ∧ o = 1024 + 4*tid ∧ tid < 256)
      (site : (b = 5 ∧ pc = 467) ∨ ∃ a < 8, b = 7+2*a ∧ pc = Scan.pc a+9)
  | leader (alone : (b = 22 ∨ b = 24) ∧ tid = 0 ∧ 2048 ≤ o)
      (site : (b = 22 ∧ pc = 559 ∧ (o = 2056 ∨ o = 2060)) ∨
        (b = 24 ∧ pc = 578 ∧ (o = 2048 ∨ o = 2052)))
  | result (candidate : b = 23 ∧ (o = 2056 ∨ o = 2060) ∧ pc = 572)

private theorem place {e : Ev (Option Nat × Loc)} (h : Access t i phase d b pc e)
    (edge : e = .acc ⟨Lane.sharedWord t o,a⟩) : o%4 = 0 ∧ Place t.2.2.val b pc o a := by
  cases h
  case release => cases edge
  all_goals
    have eq := Lachesis.Access.mk.inj (Ev.acc.inj edge)
    have addr := eq.1
    have op := eq.2
    try exact (separate addr).elim
  all_goals
    have offset := word_inj addr
    subst o a
    refine ⟨by omega,?_⟩
  case initial => exact .read rfl (by omega)
  case zero => exact .zero (by omega)
  case key => exact .read rfl (by omega)
  case unit => exact .add (by omega) _ rfl
  case bin => exact .read rfl (by omega)
  case seed => exact .scan (by omega) (.inl ⟨rfl,rfl⟩)
  case self => exact .read rfl (by omega)
  case other => exact .read rfl (by omega)
  case update x hx _ _ =>
    exact .scan (by omega) (.inr ⟨x,hx,rfl,rfl⟩)
  case default => exact .leader (by omega) (.inl ⟨rfl,rfl,by omega⟩)
  case vote => exact .read rfl (by omega)
  case next => exact .read rfl (by omega)
  case winner => exact .result (by omega)
  case read => exact .read rfl (by omega)
  case result => exact .leader (by omega) (.inr ⟨rfl,rfl,by omega⟩)

theorem aligned (h : Access t i phase d b pc (.acc ⟨Lane.sharedWord t o,a⟩)) : o%4 = 0 :=
  (place h rfl).1

theorem bin_writer (h : Access t i phase d b pc (.acc ⟨Lane.sharedWord t o,a⟩))
    (write : a.writes) (hi : o < 1024) :
    (b = 0 ∧ pc = 381 ∧ o = 4*t.2.2.val ∧ t.2.2.val < 256) ∨
    (b = 1 ∧ ∃ v, a = unitOp v) := by
  cases (place h rfl).2 with
  | read quiet => simp [write] at quiet
  | add atBin v op => exact .inr ⟨atBin.1,v,op⟩
  | _ => left; omega

theorem scan_writer (h : Access t i phase d b pc (.acc ⟨Lane.sharedWord t o,a⟩))
    (write : a.writes) (lo : 1024 ≤ o) (hi : o < 2048) :
    o = 1024+4*t.2.2.val ∧ t.2.2.val < 256 ∧
      ((b = 5 ∧ pc = 467) ∨ ∃ j < 8, b = 7+2*j ∧ pc = Scan.pc j+9) := by
  cases (place h rfl).2 with
  | read quiet => simp [write] at quiet
  | scan atLane site => exact ⟨atLane.2.2.2.1,atLane.2.2.2.2,site⟩
  | _ => omega

theorem pair_writer (h : Access t i phase d b pc (.acc ⟨Lane.sharedWord t o,a⟩))
    (write : a.writes) (lo : 2048 ≤ o) :
    (b = 22 ∧ pc = 559 ∧ (o = 2056 ∨ o = 2060) ∧ t.2.2.val = 0) ∨
    (b = 23 ∧ pc = 572 ∧ (o = 2056 ∨ o = 2060)) ∨
    (b = 24 ∧ pc = 578 ∧ (o = 2048 ∨ o = 2052) ∧ t.2.2.val = 0) := by
  cases (place h rfl).2 with
  | read quiet => simp [write] at quiet
  | leader alone site => rcases site with s|s <;> omega
  | _ => omega

theorem shared_offset (ho : o%4 = 0) (hp : p%4 = 0)
    (hl : l ∈ Lane.sharedWord t o) (hr : l ∈ Lane.sharedWord u p) : o = p := by
  simp only [Lane.sharedWord,List.mem_map,List.mem_range] at hl hr
  obtain ⟨x,hx,h⟩ := hl
  obtain ⟨y,hy,g⟩ := hr
  have byte := (Loc.byte.inj (Prod.mk.inj (h.trans g.symm)).2).2.2
  omega

theorem shared_cases {phase' : Nat} (left : Access t i phase d b pc (.acc ⟨Lane.sharedWord t o,a⟩))
    (right : Access u i phase' d b q (.acc ⟨Lane.sharedWord u p,c⟩))
    (write : a.writes) (hl : l ∈ Lane.sharedWord t o) (hr : l ∈ Lane.sharedWord u p) :
    o = p ∧ ((t.2.2.val = u.2.2.val ∧ pc = q ∧ b ≠ 1) ∨
      (b = 1 ∧ ∃ v w, a = unitOp v ∧ c = unitOp w) ∨ (b = 23 ∧ pc = 572 ∧ q = 572)) := by
  obtain ⟨ho,ka⟩ := place left rfl
  obtain ⟨hp,kb⟩ := place right rfl
  have eq := shared_offset ho hp hl hr
  refine ⟨eq,?_⟩
  cases ka with
  | read quiet => simp [write] at quiet
  | zero | leader => cases kb <;> left <;> omega
  | scan _ site =>
    left
    cases kb with
    | scan _ site' =>
      rcases site with h|⟨x,hx,h,ep⟩ <;> rcases site' with g|⟨y,hy,g,eq'⟩
      · omega
      · omega
      · omega
      · obtain rfl : x = y := by omega
        exact ⟨by omega,ep.trans eq'.symm,by omega⟩
    | _ => omega
  | add x v hv =>
    cases kb with
    | add y w hw => exact .inr (.inl ⟨x.1,v,w,hv,hw⟩)
    | _ => left; omega
  | result => cases kb <;> right <;> right <;> omega

end Lachesis.TopkMask.Radix.Access
#print axioms Lachesis.TopkMask.Radix.Access.shared_cases
