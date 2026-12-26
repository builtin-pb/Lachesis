import Kernels.TopK.X2

/-! # An exact round: the zeros and the counts -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A bin's address in a round of 2,048 bins. -/
abbrev binA (x : Nat) : Nat := 1280 + (0 + 4 * x)

/-- A score's turn in a round: it is counted if it is in question. -/
def cntT (co ad_ : Nat → Nat) (_ K : Nat) (X : Tree) : Tree := br (co K) (bump (ad_ K) X) X

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **Two words cleared by every thread**: the bins `q` and `q + 1024`. -/
theorem clear2 {n B b : Nat} {M : Mem} {Ts Tn : Nat → Tree} {site : Nat} (hM : Mid k d ρ (blk h hρ 0) M)
    (hT : ∀ q < 1024, Ts q = .tau (.act (.st (.sp .shared) 4 (1280 + 4 * q) [0]) fun _ => .tau (.act (.st (.sp .shared) 4 (1280 + (4 * q + 4096)) [0]) fun _ => Tn q))) (hbar : ∀ q < 1024, ∃ K, Tn q = .act (.bar site) K)
    (next : ∀ M' Ts, Mid k d ρ (blk h hρ 0) M' → (∀ x < 2048, Holds4 M' (blk h hρ 0) (4 * x) 0) → (∀ o v, 8192 ≤ o → Holds4 M (blk h hρ 0) o v → Holds4 M' (blk h hρ 0) o v) → (∀ q < 1024, Ts q = (Tn q).next []) → Solo h hρ (B + 46) n (b + 1) M' Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  have hrest (q : Nat) (hq : q < 1024) : (Tn q).rests ∧ (Tn q).halts := by obtain ⟨K, e⟩ := hbar q hq; rw [e]; exact ⟨rfl, rfl⟩
  have mem {q : Nat} {e : Eff} (he : e ∈ [Eff.put (wd (blk h hρ 0) (4 * q)) 0, .put (wd (blk h hρ 0) (4 * q + 4096)) 0]) : ∃ i < 2, e = .put (wd (blk h hρ 0) (4 * q + 4096 * i)) 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
  refine Solo.phase h hρ (R := fun q l => ∃ i < 2, l ∈ wd (blk h hρ 0) (4 * q + 4096 * i)) (A := fun _ => False) (B := B + 46) (fun q es T => q < 1024 ∧ es = [.put (wd (blk h hρ 0) (4 * q)) 0, .put (wd (blk h hρ 0) (4 * q + 4096)) 0] ∧ T = Tn q)
    hM (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    obtain ⟨K, e⟩ := hbar q hq
    refine Free.st' (st_into h hρ rfl (by simp; omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨0, by omega, ?_⟩) fun _ => Free.st' (st_into h hρ rfl (by simp; omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨1, by omega, ?_⟩) fun _ => by rw [e]; exact .inl rfl
    all_goals
      obtain rfl : i = 0 := by simpa using hi
      exact hl
  · refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = [.put (wd (blk h hρ 0) (4 * q)) 0, .put (wd (blk h hρ 0) (4 * q + 4096)) 0] ∧ T = Tn q) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2.2]; exact (hrest q hT.1).2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    exact .tau (n := B + 44) (Lw.stS h hρ (n := B + 43) rfl (by simp; omega) (by simp) (by simp <;> omega) (.tau (n := B + 42) (Lw.stS h hρ (n := B + 41) rfl (by simp; omega) (by simp) (by simp <;> omega) (.stop ⟨hq1, by simp, rfl⟩ (hrest q' hq1).1))))
  · rw [hP.2.1]; intro e he
    obtain ⟨i, _, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨i, _, rfl⟩ := mem hx; obtain ⟨i', _, rfl⟩ := mem hy
      by_cases e : 4 * q + 4096 * i = 4 * q' + 4096 * i'
      · exact .inr ⟨by rw [e], rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨site, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' hM' (fun x hx => ?_) (fun o v ho hv => hv.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2.2]; exact hbar q hq
    · have hx' : .put (wd (blk h hρ 0) (4 * x)) 0 ∈ es (x % 1024) := by
        rw [(hP _ (by omega)).2.1]
        by_cases hx1 : x < 1024
        · rw [show x % 1024 = x by omega]; exact .head _
        · rw [show 4 * x = 4 * (x % 1024) + 4096 by omega]; exact .tail _ (.head _)
      exact fun j hj => hput _ (by omega) _ _ hx' j _ (by simp [wd, hj])
    · rw [(hP q hq).2.1] at hx
      obtain ⟨i, _, rfl⟩ := mem hx
      exact wd_disj (o := o) (o' := 4 * q + 4096 * i) (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2.2]

/-- The memory of an exact round: the bins' counts by `CU`, the pivot's top bits `p` and how many are still to be found. -/
structure Xh (k : KLaunch) (d : KDecoded) (ρ c : Nat) (cn : Nat → Nat) (p rem : Nat) (M : Mem) : Prop extends Mid k d ρ c M where
  hist : ∀ x < 2048, Holds4 M c (4 * x) (cn x)
  piv : Holds4 M c 8320 p
  rem_ : Holds4 M c 8324 rem

/-- One score's count. -/
def gcnt (c : Nat) (Iq : Nat → Prop) [DecidablePred Iq] (dg : Nat → Nat) (i x : Nat) : List Eff := if Iq i then [.tick (wd c (4 * dg i)) (.alu (.add 32)) 1 x] else []

theorem ticks_cn {c x : Nat} {Iq : Nat → Prop} [DecidablePred Iq] {dg y : Nat → Nat} : ∀ {l : List Nat}, (ticksAt (wd c (4 * x)) (l.flatMap fun i => gcnt c Iq dg i (y i))).length = (l.filter fun i => Iq i ∧ dg i = x).length ∧ ∀ z ∈ ticksAt (wd c (4 * x)) (l.flatMap fun i => gcnt c Iq dg i (y i)), z.1 = .alu (.add 32) ∧ z.2.1 = 1
  | [] => by simp [ticksAt]
  | i :: l => by
    classical
    obtain ⟨h1, h2⟩ := ticks_cn (c := c) (x := x) (Iq := Iq) (dg := dg) (y := y) (l := l)
    have e : ticksAt (wd c (4 * x)) ((i :: l).flatMap fun i => gcnt c Iq dg i (y i)) = ticksAt (wd c (4 * x)) (gcnt c Iq dg i (y i)) ++ ticksAt (wd c (4 * x)) (l.flatMap fun i => gcnt c Iq dg i (y i)) := by
      rw [List.flatMap_cons]; unfold ticksAt; exact List.filterMap_append ..
    have e2 : ticksAt (wd c (4 * x)) (gcnt c Iq dg i (y i)) = if Iq i ∧ dg i = x then [(.alu (.add 32), 1, y i)] else [] := by
      unfold gcnt
      by_cases hi : Iq i
      · rw [ite_eq_left hi]
        by_cases hd : dg i = x
        · rw [ite_eq_left ⟨hi, hd⟩, hd]; simp [ticksAt]
        · rw [ite_eq_right fun h => hd h.2]
          have : ¬wd c (4 * dg i) = wd c (4 * x) := fun h => hd (by have := wd_inj h; omega)
          simp [ticksAt, this]
      · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1]; rfl
    rw [e, e2]
    by_cases hb : Iq i ∧ dg i = x
    · rw [ite_eq_left hb, List.filter_cons_of_pos (by simpa using hb)]
      exact ⟨by simp [h1], fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exacts [⟨rfl, rfl⟩, h2 z hz]⟩
    · rw [ite_eq_right hb, List.filter_cons_of_neg (by simpa using hb)]
      exact ⟨by simpa using h1, fun z hz => h2 z (by simpa using hz)⟩
end
end Lachesis.TopK
