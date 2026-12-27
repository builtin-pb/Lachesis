import Kernels.GatedDelta.NumPlace
import Kernels.GatedDelta.NumPairHeld
import Kernels.GatedDelta.NumPath
import Kernels.GatedDelta.NumInverse

/-! # The 128 threads of warps 0 to 3 in a pair of chunks -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat}

/-- An anchor, which a wait or an arrival is, stands at its cue. -/
theorem Scene.Does.stands {t : Thread k} {a pc : Nat} {o : Op} {G : Nat → Nat} {x : Tree.Item} {c : Cue} {b : MbOp} (D : σ.Does t a pc o G x) (hc : (i,n,c) ∈ σ.lines t)
    (t₀ : (o.action (env k d t) t pc G).tick = some b) (s : c.sync.tick t i n = some b) : σ.Stands t a i n c := by
  obtain ⟨r,g⟩ := List.mem_iff_getElem?.mp hc
  have e := σ.anchor D.tag (by rw [D.act]; exact t₀) g s
  refine ⟨by rw [e]; exact g,fun l => ?_,x,D.tag,fun l => ?_⟩
  · have : c.sync = .none := l.1
    rw [this] at s; cases s
  · have := l.1; rw [D.act,t₀] at this; cases this

theorem Scene.Stands.at_ {t : Thread k} {a : Nat} {c : Cue} (S : σ.Stands t a i n c) : σ.During t a n c.pos c.pos := by
  intro s hs _
  cases S.cue.symm.trans hs
  exact ⟨rfl,le_rfl,le_rfl⟩

namespace Inverse
set_option maxRecDepth 100000

theorem powers_map {α : Type} {f : Code → α} (h : ∀ w o o' ds q, f (.op q (.ld w o ds)) = f (.op q (.ld w o' ds))) (p n : Nat) : (powers p n).map f = (powers p 0).map f := by
  unfold powers
  simp only [List.map_append,List.map_flatMap]
  congr 1
  · split
    · simp only [List.map_cons,List.map_nil]; rw [h _ (gate n (col p)) (gate 0 (col p)),h _ (gate (n+1) (col p)) (gate (0+1) (col p))]
    · rfl
  · refine List.flatMap_congr fun k _ => ?_
    generalize col p + _ + _ = z
    by_cases g : z ≤ row p
    · simp only [g,ite_true,List.map_cons,List.map_nil]; rw [h _ _ (gate (0+k%2) z)]
    · simp only [g,ite_false]

/-- What a function of the lines and their shape says of a pair does not depend on the chunk, and of the other parts not on the thread. -/
theorem pair_map {p i n : Nat} {α : Type} {f : Code → α} (g : (gates p i n).map f = (gates 0 0 0).map f) (b : (betas p i n).map f = (betas 0 0 0).map f) (s : (part2 p i n).map f = (part2 0 0 0).map f)
    (u : (kept p i n).map f = (kept 0 0 0).map f) (w : (weighed p i n).map f = (weighed 0 0 0).map f) (h : ∀ w o o' ds q, f (.op q (.ld w o ds)) = f (.op q (.ld w o' ds))) :
    (pair p i n).map f = (gates 0 0 0).map f ++ ((powers p 0).map f ++ tail_.map f) := by
  unfold pair part1 tail_
  simp only [List.map_append,List.append_assoc,g,b,s,u,w,powers_map h p n]

macro "each_part" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine pair_map ?_ ?_ ?_ ?_ ?_ fun _ _ _ _ _ => rfl <;>
    simp only [gates,betas,part2,scaled,diagonal,joined,kept,weighed,hold,tell,List.map_append,List.map_cons,List.map_nil,$ls,*]))

theorem pair_shape (p i n : Nat) : (pair p i n).map Code.shape = (gates 0 0 0).map Code.shape ++ ((powers p 0).map Code.shape ++ tail_.map Code.shape) := by each_part [Code.shape,Op.reads,Op.outs]
theorem pair_mark (p i n : Nat) : (pair p i n).map Code.mark = (gates 0 0 0).map Code.mark ++ ((powers p 0).map Code.mark ++ tail_.map Code.mark) := by each_part [Code.mark,Op.meets]
theorem pair_store (p i n : Nat) : (pair p i n).map Code.store = (gates 0 0 0).map Code.store ++ ((powers p 0).map Code.store ++ tail_.map Code.store) := by each_part [Code.store,Op.stores,Bool.false_eq_true,↓reduceIte]
theorem marks_eq (p i n : Nat) : (pair p i n).map Code.mark = marks p := by unfold marks; rw [pair_mark,pair_mark]

/-- The meetings before a line, one number for the lanes of a warp. -/
theorem ahead_eq {pc p : Nat} : ahead_ pc (marks p) = ahead_ pc (marks 0) := by
  have app (a b : List (Nat × Nat)) : ahead_ pc (a ++ b) = ahead_ pc a + ahead_ pc b := by unfold ahead_; simp
  have no0 (p : Nat) : ahead_ pc ((powers p 0).map Code.mark) = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    unfold powers at hc
    rcases List.mem_append.mp hc with h | h
    · split at h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl
      · cases h
    · obtain ⟨_,-,h⟩ := List.mem_flatMap.mp h
      dsimp only at h
      generalize col p + _ + _ = z at h
      by_cases g : z ≤ row p
      · rw [ite_eq_left g] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl
      · rw [ite_eq_right g] at h
        obtain rfl := List.mem_singleton.mp h; rfl
  unfold marks
  rw [pair_mark,pair_mark 0]
  simp only [app,no0]

/-! ## The lines hold in the last file -/

theorem settle_on (bad : List Nat) (l : List Stretch) : settle bad l = settleOn bad (true,0) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [settle,settleOn,ih]

theorem settle_append {bad : List Nat} {r : Bool × Nat} {l l' : List Stretch} : settleOn bad r (l ++ l') = settleOn bad (settleOn bad r l') l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,settleOn,settleOn,ih]

/-- What is written after is at most `M`. -/
def Under (r : Bool × Nat) (M : Nat) : Prop := r.1 = true ∧ ∀ x, bit r.2 x = true → bit M x = true

theorem Under.on {bad bad' : List Nat} {r : Bool × Nat} {M : Nat} (h : Under r M) {l : List Code} (sub : ∀ q ∈ bad, q ∈ bad') (ok : (settleTo bad l (true,M)).1 = true) : Under (settleTo bad' l r) (settleTo bad l (true,M)).2 := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨o,A⟩ := r
    unfold settleTo at ok ih ⊢
    rw [List.map_cons,settleOn] at ok ⊢
    rw [settleOn]
    generalize settleOn bad (true,M) (l.map Code.shape) = u at ok ih ⊢
    generalize settleOn bad' (o,A) (l.map Code.shape) = v at ih ⊢
    obtain ⟨u1,u2⟩ := u
    obtain ⟨v1,v2⟩ := v
    dsimp only at ok ⊢
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨k1,k2⟩,k3⟩,k4⟩ := ok
    obtain ⟨i1,i2⟩ := ih k1
    dsimp only at i1 i2
    have no {x : Nat} (hx : (!bit u2 x) = true) : (!bit v2 x) = true := by
      cases e : bit v2 x with
      | false => rfl
      | true => rw [i2 x e] at hx; cases hx
    refine ⟨?_,fun x hx => ?_⟩
    · simp only [Bool.and_eq_true]
      refine ⟨⟨⟨i1,List.all_eq_true.mpr fun q hq => ?_⟩,List.all_eq_true.mpr fun x hx => no (List.all_eq_true.mp k3 x hx)⟩,k4⟩
      have := List.all_eq_true.mp k2 q hq
      rw [Bool.or_eq_true,Bool.and_eq_true] at this ⊢
      exact this.imp (fun h => by simpa using sub q (by simpa using h)) fun h => ⟨h.1,List.all_eq_true.mpr fun x hx => no (List.all_eq_true.mp h.2 x hx)⟩
    · dsimp only at hx ⊢
      rw [bit_eq,bits1_bit] at hx ⊢
      exact hx.imp (fun h => by have := i2 x (by rw [bit_eq]; exact h); rwa [bit_eq] at this) fun h => h

theorem Under.le {r : Bool × Nat} {M M' : Nat} (h : Under r M) (le : ∀ x, bit M x = true → bit M' x = true) : Under r M' := ⟨h.1,fun x hx => le x (h.2 x hx)⟩

/-- The columns that the step `j` is of, and whether it has a power there. -/
def stepCol (p j : Nat) : Nat := col p + (1 + j/2) + if 16 ≤ 1 + j/2 then 16 else 0
/-- The lines that do not hold in the end: those that count, and the zeros where a power comes after. -/
def tangled (p : Nat) : List Nat := [559,563,567,568,579,581,987,991,995,996,1007,1009,1023,1157,1159,1992] ++ (if col p ≤ row p then [589,590] else []) ++
  (List.range 62).flatMap fun j => if stepCol p j ≤ row p then [599+6*j] else []

theorem Under.fit {bad bad' : List Nat} {r : Bool × Nat} {M M' : Nat} (h : Under r M) {l : List Code} (sub : ∀ q ∈ bad, q ∈ bad') (ok : settles bad l M M' = true) : Under (settleTo bad' l r) M' := by
  unfold settles at ok
  generalize e : settleTo bad l (true,M) = u at ok
  obtain ⟨o,m⟩ := u
  simp only [Bool.and_eq_true,Nat.beq_eq] at ok
  refine (h.on sub (by rw [e]; exact ok.1)).le fun x hx => ?_
  rw [e] at hx
  rw [bit_eq] at hx ⊢
  rw [← ok.2,Nat.testBit_or,hx]; rfl

theorem settle_nil {bad : List Nat} {r : Bool × Nat} : settleTo bad [] r = r := rfl
theorem settle_to {bad : List Nat} {r : Bool × Nat} {l l' : List Code} : settleTo bad (l ++ l') r = settleTo bad l (settleTo bad l' r) := by
  unfold settleTo; rw [List.map_append,settle_append]

theorem powers_shape (p : Nat) : (powers p 0).map Code.shape = (first (decide (col p ≤ row p)) ++ (List.range' 0 62).flatMap fun j => step (decide (stepCol p j ≤ row p)) j).map Code.shape := by
  unfold powers first
  rw [List.map_append,List.map_append,← List.range_eq_range',List.map_flatMap,List.map_flatMap]
  congr 1
  · by_cases g : col p ≤ row p <;> simp only [g,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true] <;> rfl
  · refine List.flatMap_congr fun j _ => ?_
    unfold step
    change List.map _ (_ :: if stepCol p j ≤ row p then _ else _) = _
    by_cases g : stepCol p j ≤ row p <;> simp only [g,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true] <;> rfl

theorem steps_under (p : Nat) {r : Bool × Nat} (t : Under r (ahead 62)) : ∀ m ≤ 62, Under (settleTo (tangled p) ((List.range' (62-m) m).flatMap fun j => step (decide (stepCol p j ≤ row p)) j) r) (ahead (62-m)) := by
  intro m
  induction m with
  | zero => intro _; rw [List.range'_zero,List.flatMap_nil,settle_nil,Nat.sub_zero]; exact t
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    obtain ⟨j,hj⟩ : ∃ j, 62-(m+1) = j := ⟨_,rfl⟩
    rw [hj,List.range'_succ,List.flatMap_cons,settle_to]
    rw [show 62-m = j+1 by omega] at ih
    refine ih.fit (fun q hq => ?_) (steps_settle (by omega) _)
    split at hq
    · next g =>
      obtain rfl := List.mem_singleton.mp hq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),by rw [ite_eq_left (by simpa using g)]; exact .head _⟩)
    · cases hq

theorem base_sub (p : Nat) : ∀ q ∈ base, q ∈ tangled p := fun q h => List.mem_append_left _ (List.mem_append_left _ h)

theorem tail_under (p : Nat) : Under (settleTo (tangled p) tail_ (true,0)) (ahead 62) := Under.fit (M := 0) ⟨rfl,fun _ h => h⟩ (base_sub p) tail_ok

theorem first_under (p : Nat) {r : Bool × Nat} (h : Under r (ahead 0)) : (settleTo (tangled p) (gates 0 0 0 ++ first (decide (col p ≤ row p))) r).1 = true :=
  (h.fit (fun q hq => by
    rcases List.mem_append.mp hq with h | h
    · exact base_sub p q h
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      by_cases g : col p ≤ row p <;> simpa [g] using h) (first_settle _)).1

theorem holds (p i n : Nat) : (settle (tangled p) ((pair p i n).map Code.shape)).1 = true := by
  have f := first_under p (steps_under p (tail_under p) 62 le_rfl)
  rw [settle_to] at f
  unfold settleTo at f
  rw [settle_on,pair_shape,powers_shape,List.map_append,List.append_assoc,settle_append,settle_append,settle_append]
  exact f
end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.holds
