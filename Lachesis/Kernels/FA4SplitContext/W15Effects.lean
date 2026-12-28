import Kernels.FA4SplitContext.W15Safe

/-! # Effects of W15 on the issued path

All warp prefix operands and the returned request are numbers. The
protocol words have separate proofs of definedness.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j n o i pc : Nat} {x : Entry Location}

inductive Effect (c : Call) (p : Launched) (t : S.Thread) (step : Entry Location) : Ev Location → Prop where
  | quiet {y : Ev Location} (fp : y.fp=[]) (not_acc : ∀ a, y ≠ .acc a) : Effect c p t step y
  | arg {j o k n : Nat} (fit : j < 26) :
      Effect c p t step (.acc ⟨Tile.field t j o k,.read .weak .ret (.num n)⟩)
  | input {x : Buffer} {b n : Nat} (kind : x = Buffer.cuQ ∨ x = .counts) (fit : 4*b+4 ≤ c.bytes x) :
      Effect c p t step (.acc ⟨Tile.words c p.ℓ x b,.read .weak .ret (.num n)⟩)
  | warp {y : Ev Location} (m) (fp : y.fp = [(S.prog.env t).meet full m]) : Effect c p t step y
  | bar {y : Ev Location} (fp : y.fp = [(S.prog.env t).bar 0]) : Effect c p t step y
  | adj {v} (tag : step = Tile.adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))) : Effect c p t step (.acc ⟨[(some 1,.wg t.2.1.val (t.2.2.val/128))],
      .rmw .weak (.wg 180 ((S.prog.env t).tid%wgThreads) (S.prog.env t).wgLanes) none v⟩)
  | inc {n : Nat} : Effect c p t step (update c p (.num n))

  | wait {s q v} (empty : Bool) : Effect c p t step
      (.acc ⟨Tile.shared t.2.1.val (offset empty) 8,.read (.strong s .cta) q v⟩)
  | arrive {v} (empty : Bool) : Effect c p t step (publishAt t.2.1.val empty v)
  | receive {n : Nat} : Effect c p t step
      (.acc ⟨Tile.shared t.2.1.val 2392 4,.read .weak .ret (.num n)⟩)
  | store {o n : Nat} (lo : 2384 ≤ o) (hi : o+4 ≤ 2400) :
      Effect c p t step (.acc ⟨Tile.shared t.2.1.val o 4,.write .weak n⟩)

def Effects (c : Call) (p : Launched) (t : S.Thread) (x : Entry Location) :=
  ∀ ⦃m r⦄, x.shape m r → x.reply r → ∀ y ∈ r.own.flatten, Effect c p t x y

namespace Effects

theorem arg {k} (fit : j < 26) :
    Effects c p t (read pc (Tile.field t j o k) n) := by
  rintro _ _ _ rfl y h
  simp at h
  subst y
  exact .arg fit

theorem par (H : History c S p f a) (ht : t.1.val=1) (fit : j < 26) :
    Effects c p t (read pc (Tile.params t j) n) := by
  have eq : Tile.params t j = Tile.field t j 0 4 := by
    unfold Tile.params Tile.field
    rw [Tile.second H ht,Tile.kernel H]
  rw [eq]
  exact arg fit


theorem pair {k i v} (fit : j < 26) :
    Effects c p t (twins pc (Tile.field t j o k) (Tile.field t j i k) n v) := by
  rintro _ _ _ rfl y h
  simp at h
  rcases h with rfl|rfl <;> exact .arg fit

theorem warp {v} : Effects c p t (exchange (S.prog.env t) pc v) := by
  intro m r shape reply y h
  obtain ⟨_,_,_,_,rfl⟩ := exchange_done shape reply
  simp [syncEvs,meetEv] at h
  rcases h with rfl|rfl|rfl
  · exact .warp _ rfl
  all_goals exact .warp _ rfl

theorem bar : Effects c p t (barrier (S.prog.env t) pc) := by
  intro m r shape reply y h
  obtain ⟨_,_,_,_,rfl⟩ := barrier_done shape reply
  simp [syncEvs,meetEv,barEvs] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .warp _ rfl
  all_goals first | exact .warp _ rfl | exact .bar rfl

theorem adj :
    Effects c p t (Tile.adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))) := by
  rintro m r ⟨s,u,hs,_,rfl|⟨rfl,fail⟩⟩ reply y h
  · simp [syncEvs,meetEv] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact .warp _ rfl
    · exact .warp _ rfl
    · exact .warp _ rfl
    exact .adj rfl

  have got := reply _ _ u.ins rfl
  have agree : Compatible 180 (fun _ => 0) u.ins := fun j _ h => Option.some.inj (h.symm.trans (got j))
  rw [agree.site hs] at fail
  contradiction

theorem start : Effects c p t Tile.start := by
  rintro _ _ rfl _ y h
  simp at h
  subst y
  exact .quiet rfl (by intro a h; cases h)

theorem leave : Effects c p t Tile.leave := by
  rintro _ _ rfl _ y h
  simp at h
  subst y
  exact .quiet rfl (by intro a h; cases h)

theorem init : Effects c p t (Tile.initFence pc) := by
  rintro _ _ rfl _ y h
  simp at h
  subst y
  exact .quiet rfl (by intro a h; cases h)

set_option maxHeartbeats 1100000 in
theorem opening (hx : x ∈ Tile.opening c t) : Effects c p t x := by
  simp only [Tile.opening,Tile.arguments,Tile.prologue,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at hx
  repeat' first
    | have eq : x = _ := hx; subst x; first
      | exact arg (by decide) | exact pair (by decide) | exact start | exact warp
      | exact bar | exact adj | exact init
    | rcases hx with hx|hx

end Effects
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Effects.opening
